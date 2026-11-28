// SPDX-License-Identifier: 0BSD

use alloc::{boxed::Box, string::String, vec::Vec};
use core::{error::Error, fmt, num::NonZeroUsize};

use beaconcrypt_crypto::{TryCryptoRng, crypto_generichash};
use zeroize::Zeroizing;

use crate::server::{
	ProviderServer, ReceiveTransition, RecvState, RegResponse, RegistrationOutput, SendState,
	Server,
};
use crate::{Decrypted, Encrypted, SendOutcome};

const SNAPSHOT_MAGIC: &[u8; 16] = b"beaconcrypt-snap";
const SNAPSHOT_VERSION: u16 = 4;
const SNAPSHOT_KIND_SERVER: u8 = 1;
const SNAPSHOT_RESERVED: u8 = 0;
const LINEAGE_SIZE: usize = 32;
const DIGEST_SIZE: usize = 32;
const HEADER_SIZE: usize = SNAPSHOT_MAGIC.len() + 2 + 1 + 1 + LINEAGE_SIZE + 8 + DIGEST_SIZE + 8;

/// Stable, non-secret identifier for one persistence lineage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SnapshotLineage([u8; LINEAGE_SIZE]);

impl SnapshotLineage {
	/// Generate a fresh lineage identifier from caller-provided cryptographic entropy.
	pub fn generate_with_rng<R: TryCryptoRng + ?Sized>(
		rng: &mut R,
	) -> Result<Self, PersistenceError> {
		let mut bytes = [0; LINEAGE_SIZE];
		rng.try_fill_bytes(&mut bytes)
			.map_err(|_| PersistenceError::Initialization)?;
		Ok(Self(bytes))
	}

	pub const fn from_bytes(bytes: [u8; LINEAGE_SIZE]) -> Self {
		Self(bytes)
	}

	pub const fn as_bytes(&self) -> &[u8; LINEAGE_SIZE] {
		&self.0
	}
}

/// The value compared atomically by a [`SnapshotStore`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SnapshotHead {
	lineage: SnapshotLineage,
	generation: u64,
	digest: [u8; DIGEST_SIZE],
}

impl SnapshotHead {
	/// Reconstruct a store's trusted comparison value without authenticating its provenance.
	/// Callers must obtain these fields from their authoritative storage domain.
	pub const fn from_parts(
		lineage: SnapshotLineage,
		generation: u64,
		digest: [u8; DIGEST_SIZE],
	) -> Self {
		Self {
			lineage,
			generation,
			digest,
		}
	}

	pub const fn lineage(self) -> SnapshotLineage {
		self.lineage
	}

	pub const fn generation(self) -> u64 {
		self.generation
	}

	pub const fn digest(self) -> [u8; DIGEST_SIZE] {
		self.digest
	}
}

/// Inert server-state bytes supplied by a trusted [`SnapshotStore`].
///
/// This type has no conversion to operational ratchet state. Activation is available only through
/// [`PersistentServer::restore`], which validates the canonical encoding and wins a store CAS first.
/// The envelope digest is an exact-byte identity for CAS and parent links, not an authenticator.
pub struct ServerSnapshot {
	bytes: Zeroizing<Vec<u8>>,
}

impl ServerSnapshot {
	pub fn from_bytes(bytes: Vec<u8>) -> Self {
		Self {
			bytes: Zeroizing::new(bytes),
		}
	}

	pub fn as_bytes(&self) -> &[u8] {
		self.bytes.as_slice()
	}

	pub fn head(&self) -> Result<SnapshotHead, PersistenceError> {
		let parsed = ParsedSnapshot::parse(self.as_bytes())?;
		Ok(SnapshotHead {
			lineage: parsed.lineage,
			generation: parsed.generation,
			digest: snapshot_digest(self.as_bytes())?,
		})
	}

	/// Validate the envelope's lineage, next generation and exact parent digest before a store CAS.
	/// This does not authenticate bytes, decode the payload, establish freshness or make a store atomic.
	/// The store must compare `expected` with its trusted current head under the same transaction.
	pub fn validate_successor(
		&self,
		expected: Option<&SnapshotHead>,
	) -> Result<SnapshotHead, PersistenceError> {
		let parsed = ParsedSnapshot::parse(self.as_bytes())?;
		match expected {
			Some(previous)
				if parsed.lineage != previous.lineage
					|| previous.generation.checked_add(1) != Some(parsed.generation)
					|| parsed.parent_digest != previous.digest =>
			{
				return Err(PersistenceError::StaleGeneration);
			}
			None if parsed.generation != 0 => return Err(PersistenceError::StaleGeneration),
			_ => {}
		}
		self.head()
	}

	fn encode(
		server: &Server,
		lineage: SnapshotLineage,
		generation: u64,
		parent_digest: [u8; DIGEST_SIZE],
	) -> Result<Self, PersistenceError> {
		let payload = Zeroizing::new(server.serialize_state().ok_or(PersistenceError::Encoding)?);
		let payload_len = u64::try_from(payload.len()).map_err(|_| PersistenceError::Encoding)?;
		let capacity = HEADER_SIZE
			.checked_add(payload.len())
			.ok_or(PersistenceError::Encoding)?;
		let mut bytes = Zeroizing::new(Vec::with_capacity(capacity));
		bytes.extend_from_slice(SNAPSHOT_MAGIC);
		bytes.extend_from_slice(&SNAPSHOT_VERSION.to_le_bytes());
		bytes.push(SNAPSHOT_KIND_SERVER);
		bytes.push(SNAPSHOT_RESERVED);
		bytes.extend_from_slice(lineage.as_bytes());
		bytes.extend_from_slice(&generation.to_le_bytes());
		bytes.extend_from_slice(&parent_digest);
		bytes.extend_from_slice(&payload_len.to_le_bytes());
		bytes.extend_from_slice(payload.as_bytes());
		Ok(Self { bytes })
	}

	fn decode(&self) -> Result<(Server, SnapshotHead), PersistenceError> {
		let parsed = ParsedSnapshot::parse(self.as_bytes())?;
		let payload =
			core::str::from_utf8(parsed.payload).map_err(|_| PersistenceError::InvalidSnapshot)?;
		let server = Server::deserialize_state(payload).ok_or(PersistenceError::InvalidSnapshot)?;
		let canonical = Zeroizing::new(server.serialize_state().ok_or(PersistenceError::Encoding)?);
		if canonical.as_bytes() != parsed.payload {
			return Err(PersistenceError::NonCanonicalSnapshot);
		}

		Ok((server, self.head()?))
	}
}

struct ParsedSnapshot<'a> {
	lineage: SnapshotLineage,
	generation: u64,
	parent_digest: [u8; DIGEST_SIZE],
	payload: &'a [u8],
}

impl<'a> ParsedSnapshot<'a> {
	fn parse(bytes: &'a [u8]) -> Result<Self, PersistenceError> {
		if bytes.len() < HEADER_SIZE || &bytes[..SNAPSHOT_MAGIC.len()] != SNAPSHOT_MAGIC {
			return Err(PersistenceError::InvalidSnapshot);
		}
		let mut offset = SNAPSHOT_MAGIC.len();
		let version = read_u16(bytes, &mut offset)?;
		if version != SNAPSHOT_VERSION
			|| take_byte(bytes, &mut offset)? != SNAPSHOT_KIND_SERVER
			|| take_byte(bytes, &mut offset)? != SNAPSHOT_RESERVED
		{
			return Err(PersistenceError::InvalidSnapshot);
		}
		let lineage = SnapshotLineage(take_array(bytes, &mut offset)?);
		let generation = read_u64(bytes, &mut offset)?;
		let parent_digest: [u8; DIGEST_SIZE] = take_array(bytes, &mut offset)?;
		if generation == 0 && parent_digest != [0; DIGEST_SIZE] {
			return Err(PersistenceError::InvalidSnapshot);
		}
		let payload_len = usize::try_from(read_u64(bytes, &mut offset)?)
			.map_err(|_| PersistenceError::InvalidSnapshot)?;
		if offset != HEADER_SIZE {
			return Err(PersistenceError::InvalidSnapshot);
		}
		let payload_end = offset
			.checked_add(payload_len)
			.ok_or(PersistenceError::InvalidSnapshot)?;
		if payload_end != bytes.len() {
			return Err(PersistenceError::InvalidSnapshot);
		}
		Ok(Self {
			lineage,
			generation,
			parent_digest,
			payload: &bytes[offset..payload_end],
		})
	}
}

fn take_byte(bytes: &[u8], offset: &mut usize) -> Result<u8, PersistenceError> {
	let value = *bytes
		.get(*offset)
		.ok_or(PersistenceError::InvalidSnapshot)?;
	*offset += 1;
	Ok(value)
}

fn take_array<const N: usize>(
	bytes: &[u8],
	offset: &mut usize,
) -> Result<[u8; N], PersistenceError> {
	let end = offset
		.checked_add(N)
		.ok_or(PersistenceError::InvalidSnapshot)?;
	let value = bytes
		.get(*offset..end)
		.ok_or(PersistenceError::InvalidSnapshot)?
		.try_into()
		.map_err(|_| PersistenceError::InvalidSnapshot)?;
	*offset = end;
	Ok(value)
}

fn read_u16(bytes: &[u8], offset: &mut usize) -> Result<u16, PersistenceError> {
	Ok(u16::from_le_bytes(take_array(bytes, offset)?))
}

fn read_u64(bytes: &[u8], offset: &mut usize) -> Result<u64, PersistenceError> {
	Ok(u64::from_le_bytes(take_array(bytes, offset)?))
}

fn snapshot_digest(bytes: &[u8]) -> Result<[u8; DIGEST_SIZE], PersistenceError> {
	let digest = crypto_generichash::generichash(bytes, None, DIGEST_SIZE)
		.map_err(|_| PersistenceError::Digest)?;
	digest.try_into().map_err(|_| PersistenceError::Digest)
}

/// Linearizable durable storage for one server lineage.
///
/// This store is the persistence trust anchor. `load` must return only the exact snapshot bytes
/// accepted for this lineage from a domain that protects their integrity and provenance. Neither
/// [`ServerSnapshot`] nor its unkeyed digest authenticates those bytes.
///
/// `compare_and_swap` must atomically compare the complete current [`SnapshotHead`] and durably
/// store the exact `replacement` bytes and new head before returning `true`. Implementations must
/// keep that trusted head in a rollback-resistant domain; canonical encoding and a digest do not
/// make an old generation fresh.
/// Use [`ServerSnapshot::validate_successor`] inside that transaction to check the replacement's parent link and monotone generation as well as its lineage.
/// `Ok(false)` from CAS means the comparison or successor validation was rejected. Return [`PersistenceError::Storage`]
/// for a storage failure and [`PersistenceError::CommitUnknown`] when the write may have
/// committed. A persistent owner withholds output and becomes poisoned after either write error.
pub trait SnapshotStore {
	/// Return `Ok(None)` only for an absent snapshot; report read failures as `Storage`.
	fn load(&self) -> Result<Option<ServerSnapshot>, PersistenceError>;

	fn compare_and_swap(
		&mut self,
		expected: Option<&SnapshotHead>,
		replacement: &ServerSnapshot,
	) -> Result<bool, PersistenceError>;
}

impl<S: SnapshotStore + ?Sized> SnapshotStore for Box<S> {
	fn load(&self) -> Result<Option<ServerSnapshot>, PersistenceError> {
		(**self).load()
	}

	fn compare_and_swap(
		&mut self,
		expected: Option<&SnapshotHead>,
		replacement: &ServerSnapshot,
	) -> Result<bool, PersistenceError> {
		(**self).compare_and_swap(expected, replacement)
	}
}

/// In-memory storage for compatibility constructors that export checkpoints for manual saving.
///
/// Importing bytes into this store explicitly trusts them as the current authoritative state.
/// It provides in-process CAS fencing, but exporting its bytes is not a durable commit and cannot
/// detect rollback to an older exported checkpoint. Deployments that need crash durability or
/// coordination between owners must supply a conforming [`SnapshotStore`] through their language's store-backed API.
#[derive(Default)]
#[cfg(any(feature = "cbinds", feature = "pybinds"))]
pub(crate) struct BindingSnapshotStore {
	snapshot: Option<Zeroizing<Vec<u8>>>,
	head: Option<SnapshotHead>,
}

#[cfg(any(feature = "cbinds", feature = "pybinds"))]
impl BindingSnapshotStore {
	pub(crate) fn from_bytes(bytes: Vec<u8>) -> Result<Self, PersistenceError> {
		let snapshot = ServerSnapshot::from_bytes(bytes);
		let head = snapshot.head()?;
		Ok(Self {
			snapshot: Some(Zeroizing::new(snapshot.as_bytes().to_vec())),
			head: Some(head),
		})
	}
}

#[cfg(any(feature = "cbinds", feature = "pybinds"))]
impl SnapshotStore for BindingSnapshotStore {
	fn load(&self) -> Result<Option<ServerSnapshot>, PersistenceError> {
		Ok(self
			.snapshot
			.as_ref()
			.map(|bytes| ServerSnapshot::from_bytes(bytes.as_slice().to_vec())))
	}

	fn compare_and_swap(
		&mut self,
		expected: Option<&SnapshotHead>,
		replacement: &ServerSnapshot,
	) -> Result<bool, PersistenceError> {
		if self.head.as_ref() != expected {
			return Ok(false);
		}
		let Ok(replacement_head) = replacement.validate_successor(expected) else {
			return Ok(false);
		};
		self.snapshot = Some(Zeroizing::new(replacement.as_bytes().to_vec()));
		self.head = Some(replacement_head);
		Ok(true)
	}
}

/// Plaintext remains protected while persistence can still reject its publication.
struct TentativeDecrypted {
	plaintext: Zeroizing<Vec<u8>>,
	key_id: u64,
	seq: u64,
}

impl From<Decrypted> for TentativeDecrypted {
	fn from(output: Decrypted) -> Self {
		Self {
			plaintext: Zeroizing::new(output.plaintext),
			key_id: output.key_id,
			seq: output.seq,
		}
	}
}

impl TentativeDecrypted {
	fn release(mut self) -> Decrypted {
		Decrypted {
			plaintext: core::mem::take(&mut *self.plaintext),
			key_id: self.key_id,
			seq: self.seq,
		}
	}
}

/// A server whose state-changing results are released only after durable CAS.
pub struct PersistentServer<S: SnapshotStore> {
	server: Server,
	store: S,
	head: SnapshotHead,
	poisoned: bool,
	// The last assigned peer identifier as of the committed head. A failed commit leaves
	// tentative state in `server`, which accessors must not report.
	committed_server_kid: u64,
	// Runtime registration limit; not part of the snapshot.
	max_peers: Option<NonZeroUsize>,
}

impl<S: SnapshotStore> PersistentServer<S> {
	#[cfg(feature = "std")]
	pub fn create(
		server_kid: u64,
		id_seed: Option<&[u8]>,
		mldsa_seed: Option<&[u8]>,
		store: S,
	) -> Result<Self, PersistenceError> {
		Self::create_with_rng(
			server_kid,
			id_seed,
			mldsa_seed,
			store,
			&mut beaconcrypt_crypto::OsRng,
		)
	}

	/// Create a fresh persistent server with caller-provided cryptographic entropy.
	pub fn create_with_rng<R: TryCryptoRng + ?Sized>(
		server_kid: u64,
		id_seed: Option<&[u8]>,
		mldsa_seed: Option<&[u8]>,
		store: S,
		rng: &mut R,
	) -> Result<Self, PersistenceError> {
		let lineage = SnapshotLineage::generate_with_rng(rng)?;
		Self::create_with_lineage_and_rng(server_kid, id_seed, mldsa_seed, store, lineage, rng)
	}

	/// Create a fresh server under an externally provisioned lineage identifier.
	///
	/// The caller must allocate each lineage to exactly one rollback-resistant store head. Reusing
	/// one identifier with independent stores creates independent trust domains and voids the
	/// single-lineage guarantee.
	#[cfg(feature = "std")]
	pub fn create_with_lineage(
		server_kid: u64,
		id_seed: Option<&[u8]>,
		mldsa_seed: Option<&[u8]>,
		store: S,
		lineage: SnapshotLineage,
	) -> Result<Self, PersistenceError> {
		Self::create_with_lineage_and_rng(
			server_kid,
			id_seed,
			mldsa_seed,
			store,
			lineage,
			&mut beaconcrypt_crypto::OsRng,
		)
	}

	/// Create a server with an externally provisioned lineage and caller-provided entropy.
	pub fn create_with_lineage_and_rng<R: TryCryptoRng + ?Sized>(
		server_kid: u64,
		id_seed: Option<&[u8]>,
		mldsa_seed: Option<&[u8]>,
		mut store: S,
		lineage: SnapshotLineage,
		rng: &mut R,
	) -> Result<Self, PersistenceError> {
		let server = Server::try_new_with_rng(server_kid, id_seed, mldsa_seed, rng)
			.map_err(|_| PersistenceError::Initialization)?;
		let snapshot = ServerSnapshot::encode(&server, lineage, 0, [0; DIGEST_SIZE])?;
		if !store.compare_and_swap(None, &snapshot)? {
			return Err(PersistenceError::StaleGeneration);
		}
		let head = snapshot.head()?;
		Ok(Self {
			committed_server_kid: server.server_kid(),
			server,
			store,
			head,
			poisoned: false,
			max_peers: None,
		})
	}

	/// Validate and activate the current snapshot supplied by the trusted store.
	///
	/// Activation itself advances the generation by CAS, so two restorers of one head cannot both
	/// become live.
	pub fn restore(mut store: S) -> Result<Self, PersistenceError> {
		let snapshot = store.load()?.ok_or(PersistenceError::MissingSnapshot)?;
		let (server, stored_head) = snapshot.decode()?;
		let generation = stored_head
			.generation
			.checked_add(1)
			.ok_or(PersistenceError::GenerationExhausted)?;
		let activated =
			ServerSnapshot::encode(&server, stored_head.lineage, generation, stored_head.digest)?;
		if !store.compare_and_swap(Some(&stored_head), &activated)? {
			return Err(PersistenceError::StaleGeneration);
		}
		let head = activated.head()?;
		Ok(Self {
			committed_server_kid: server.server_kid(),
			server,
			store,
			head,
			poisoned: false,
			max_peers: None,
		})
	}

	pub const fn head(&self) -> SnapshotHead {
		self.head
	}

	pub const fn is_poisoned(&self) -> bool {
		self.poisoned
	}

	/// Read the trusted store's committed snapshot only if it still belongs to this owner.
	/// The returned bytes contain plaintext secrets and do not authenticate themselves.
	pub fn snapshot(&self) -> Result<ServerSnapshot, PersistenceError> {
		let snapshot = self
			.store
			.load()?
			.ok_or(PersistenceError::MissingSnapshot)?;
		if snapshot.head()? != self.head {
			return Err(PersistenceError::StaleGeneration);
		}
		Ok(snapshot)
	}

	pub fn identity_pk(&self) -> &beaconcrypt_crypto::crypto_sign::PublicKey {
		self.server.identity_pk()
	}

	pub fn mldsa_public_key(&self) -> [u8; crate::auth::MLDSA_PUBLIC_KEY_LEN] {
		self.server.mldsa_public_key()
	}

	pub fn identity_key_kid(&self) -> u64 {
		self.server.identity_key_kid()
	}

	/// The last assigned peer identifier as of the committed head, including while poisoned.
	pub fn server_kid(&self) -> u64 {
		self.committed_server_kid
	}

	/// A peer's identity key, or `None` while poisoned because in-memory peers may be uncommitted.
	pub fn pk_by_kid(&self, kid: u64) -> Option<&beaconcrypt_crypto::crypto_sign::PublicKey> {
		if self.poisoned {
			return None;
		}
		self.server.pk_by_kid(kid)
	}

	/// The number of established peers, or `None` while poisoned.
	pub fn peer_count(&self) -> Option<usize> {
		(!self.poisoned).then(|| self.server.peer_count())
	}

	/// The number of retained registration replay markers, or `None` while poisoned.
	///
	/// Markers are never removed: each accepted registration costs one for the life of the lineage.
	pub fn registration_marker_count(&self) -> Option<usize> {
		(!self.poisoned).then(|| self.server.registration_marker_count())
	}

	/// Limit the number of established peers. The limit is a runtime setting, not snapshot state.
	///
	/// At the limit, acceptance fails with [`PersistenceError::CapacityExceeded`] before consuming
	/// the registration's replay marker, so the beacon may retry later. Completion checks again;
	/// an accepted registration refused there has consumed its marker and must be regenerated.
	pub fn set_max_peers(&mut self, max_peers: Option<NonZeroUsize>) {
		self.max_peers = max_peers;
	}

	pub const fn max_peers(&self) -> Option<NonZeroUsize> {
		self.max_peers
	}

	fn check_capacity(&self) -> Result<(), PersistenceError> {
		match self.max_peers {
			Some(max) if !self.poisoned && self.server.peer_count() >= max.get() => {
				Err(PersistenceError::CapacityExceeded)
			}
			_ => Ok(()),
		}
	}

	/// Retire an established peer and durably commit the removal before returning.
	///
	/// Its ratchet is erased and later frames from it are rejected like an unknown identifier's.
	/// The replay marker is kept and the identifier is never reassigned. Returns whether a peer
	/// was removed; an unknown identifier commits nothing.
	pub fn retire_peer(&mut self, kid: u64) -> Result<bool, PersistenceError> {
		self.commit_transition(|server| {
			let removed = server.retire_peer(kid);
			(removed, removed)
		})
	}

	/// A peer's ratchet position, or `None` while poisoned because it may be uncommitted.
	pub fn ratchet_status(&self, kid: u64) -> Option<crate::RatchetStatus> {
		if self.poisoned {
			return None;
		}
		self.server.ratchet_status(kid)
	}

	#[cfg(feature = "std")]
	pub fn get_shared_secret(
		&mut self,
		buffer: &[u8],
	) -> Result<Option<RegistrationOutput>, PersistenceError> {
		self.get_shared_secret_with_rng(buffer, &mut beaconcrypt_crypto::OsRng)
	}

	/// Validate a bundle with caller-provided entropy and commit its replay protection before release.
	pub fn get_shared_secret_with_rng<R: TryCryptoRng + ?Sized>(
		&mut self,
		buffer: &[u8],
		rng: &mut R,
	) -> Result<Option<RegistrationOutput>, PersistenceError> {
		self.check_capacity()?;
		self.commit_transition(|server| {
			// Acceptance inserts a replay marker only when returning its one-use token.
			let output = server.get_shared_secret_with_rng(buffer, rng);
			let changed = output.is_some();
			(output, changed)
		})
	}

	pub fn build_registration_response(
		&mut self,
		registration: RegistrationOutput,
		data: Option<&[u8]>,
	) -> Result<Option<RegResponse>, PersistenceError> {
		if !self.server.registration_response_fits(data) {
			return self.reject_oversized();
		}
		self.check_capacity()?;
		self.commit_transition(|server| {
			// Completion publishes the peer and counter together with its response.
			let output = server.build_registration_response(registration, data);
			let changed = output.is_some();
			(output, changed)
		})
	}

	pub fn encrypt_message(
		&mut self,
		bytes: &[u8],
		kid: u64,
	) -> Result<Option<Encrypted>, PersistenceError> {
		self.encrypt_message_outcome(bytes, kid)
			.map(SendOutcome::into_option)
	}

	/// Report the send's effect only after its changed state commits durably.
	/// Storage or uncertain-commit errors release no outcome and poison this owner.
	pub fn encrypt_message_outcome(
		&mut self,
		bytes: &[u8],
		kid: u64,
	) -> Result<SendOutcome<Encrypted>, PersistenceError> {
		self.commit_send(|server| server.encrypt_message_outcome(bytes, kid))
	}

	pub fn decrypt_message(&mut self, bytes: &[u8]) -> Result<Option<Decrypted>, PersistenceError> {
		Ok(self
			.commit_receive(|server| {
				server
					.decrypt_message_transition(bytes)
					.map(TentativeDecrypted::from)
			})?
			.map(TentativeDecrypted::release)
			.into_option())
	}

	pub fn encrypt_and_update(
		&mut self,
		bytes: &[u8],
		kid: u64,
	) -> Result<Option<SendState>, PersistenceError> {
		self.encrypt_and_update_outcome(bytes, kid)
			.map(SendOutcome::into_option)
	}

	/// Commit send-key consumption before releasing its outcome or observational update.
	pub fn encrypt_and_update_outcome(
		&mut self,
		bytes: &[u8],
		kid: u64,
	) -> Result<SendOutcome<SendState>, PersistenceError> {
		self.commit_send(|server| server.encrypt_and_update_outcome(bytes, kid))
	}

	pub fn decrypt_and_update(
		&mut self,
		bytes: &[u8],
	) -> Result<Option<RecvState>, PersistenceError> {
		self.receive_and_project(bytes, |server, decrypted| {
			server.try_receive_update(decrypted)
		})
	}

	pub fn encrypt_and_update_json(
		&mut self,
		bytes: &[u8],
		kid: u64,
	) -> Result<Option<String>, PersistenceError> {
		self.encrypt_and_update_json_outcome(bytes, kid)
			.map(SendOutcome::into_option)
	}

	/// Commit send-key consumption before releasing its outcome or JSON update.
	pub fn encrypt_and_update_json_outcome(
		&mut self,
		bytes: &[u8],
		kid: u64,
	) -> Result<SendOutcome<String>, PersistenceError> {
		self.commit_send(|server| {
			server
				.encrypt_and_update_json_outcome(bytes, kid)
				.map(Zeroizing::new)
		})
		.map(|outcome| outcome.map(|mut json| core::mem::take(&mut *json)))
	}

	fn reject_oversized<T>(&self) -> Result<Option<T>, PersistenceError> {
		if self.poisoned {
			Err(PersistenceError::Poisoned)
		} else {
			Ok(None)
		}
	}

	pub fn decrypt_and_update_json(
		&mut self,
		bytes: &[u8],
	) -> Result<Option<String>, PersistenceError> {
		self.receive_and_project(bytes, |server, decrypted| {
			server
				.try_receive_update(decrypted)
				.and_then(|update| update.try_render_json())
		})
	}

	fn receive_and_project<T, E>(
		&mut self,
		bytes: &[u8],
		project: impl FnOnce(&Server, Decrypted) -> Result<T, E>,
	) -> Result<Option<T>, PersistenceError> {
		// Commit the authoritative receive effect before constructing any caller-visible update.
		let transition = self.commit_receive(|server| {
			server
				.decrypt_message_transition(bytes)
				.map(TentativeDecrypted::from)
		})?;
		Self::project_receive_output(transition, |decrypted| {
			project(&self.server, decrypted.release())
		})
	}

	fn project_receive_output<T, U, E>(
		transition: ReceiveTransition<T>,
		project: impl FnOnce(T) -> Result<U, E>,
	) -> Result<Option<U>, PersistenceError> {
		match transition {
			ReceiveTransition::Rejected => Ok(None),
			ReceiveTransition::Accepted(output) => project(output)
				.map(Some)
				.map_err(|_| PersistenceError::OutputEncoding),
		}
	}

	fn commit_receive<T>(
		&mut self,
		operation: impl FnOnce(&mut Server) -> ReceiveTransition<T>,
	) -> Result<ReceiveTransition<T>, PersistenceError> {
		self.commit_transition(|server| match operation(server) {
			ReceiveTransition::Rejected => (ReceiveTransition::Rejected, false),
			ReceiveTransition::Accepted(output) => (ReceiveTransition::Accepted(output), true),
		})
	}

	fn commit_send<T>(
		&mut self,
		operation: impl FnOnce(&mut Server) -> SendOutcome<T>,
	) -> Result<SendOutcome<T>, PersistenceError> {
		self.commit_transition(|server| {
			let output = operation(server);
			let changed = output.changed();
			(output, changed)
		})
	}

	#[cfg(test)]
	fn commit<T>(
		&mut self,
		operation: impl FnOnce(&mut Server) -> T,
	) -> Result<T, PersistenceError> {
		self.commit_transition(|server| (operation(server), true))
	}

	fn commit_transition<T>(
		&mut self,
		operation: impl FnOnce(&mut Server) -> (T, bool),
	) -> Result<T, PersistenceError> {
		if self.poisoned {
			return Err(PersistenceError::Poisoned);
		}
		self.poisoned = true;
		let (output, changed) = operation(&mut self.server);
		if !changed {
			self.poisoned = false;
			return Ok(output);
		}
		let generation = self
			.head
			.generation
			.checked_add(1)
			.ok_or(PersistenceError::GenerationExhausted)?;
		let snapshot = ServerSnapshot::encode(
			&self.server,
			self.head.lineage,
			generation,
			self.head.digest,
		)?;
		let successor_head = snapshot.head()?;
		if !self.store.compare_and_swap(Some(&self.head), &snapshot)? {
			return Err(PersistenceError::StaleGeneration);
		}
		self.head = successor_head;
		self.committed_server_kid = self.server.server_kid();
		self.poisoned = false;
		Ok(output)
	}
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PersistenceError {
	MissingSnapshot,
	InvalidSnapshot,
	NonCanonicalSnapshot,
	StaleGeneration,
	GenerationExhausted,
	Encoding,
	OutputEncoding,
	Initialization,
	Digest,
	Poisoned,
	/// The store failed before it could confirm a read or write.
	Storage,
	/// A write may have committed; restore authoritative state before retrying.
	CommitUnknown,
	/// The configured peer limit is reached. Nothing was committed and the owner remains usable.
	CapacityExceeded,
}

impl fmt::Display for PersistenceError {
	fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
		let message = match self {
			Self::MissingSnapshot => "snapshot store is empty",
			Self::InvalidSnapshot => "invalid server snapshot",
			Self::NonCanonicalSnapshot => "non-canonical server snapshot payload",
			Self::StaleGeneration => "snapshot generation compare-and-swap failed",
			Self::GenerationExhausted => "snapshot generation exhausted",
			Self::Encoding => "server snapshot encoding failed",
			Self::OutputEncoding => "receive output encoding failed after commit",
			Self::Initialization => "failed to initialize snapshot dependencies",
			Self::Digest => "failed to compute snapshot identity digest",
			Self::Poisoned => "persistent server is poisoned after a failed commit",
			Self::Storage => "snapshot storage operation failed",
			Self::CommitUnknown => "snapshot commit outcome is unknown",
			Self::CapacityExceeded => "peer capacity reached",
		};
		formatter.write_str(message)
	}
}

impl Error for PersistenceError {}

#[cfg(test)]
mod tests {
	use super::*;
	#[cfg(feature = "beacon")]
	use crate::ratchet::RATCHET_MAX_GAP;
	#[cfg(feature = "beacon")]
	use crate::{Beacon, ProviderBeacon};

	#[test]
	fn successor_validation_binds_lineage_generation_and_parent() {
		let server = Server::try_new(19, Some(&[9; 32]), Some(&[10; 32])).unwrap();
		let lineage = SnapshotLineage::from_bytes([1; LINEAGE_SIZE]);
		let initial = ServerSnapshot::encode(&server, lineage, 0, [0; DIGEST_SIZE]).unwrap();
		let head = initial.validate_successor(None).unwrap();
		let successor = ServerSnapshot::encode(&server, lineage, 1, head.digest()).unwrap();
		assert_eq!(
			successor.validate_successor(Some(&head)).unwrap(),
			successor.head().unwrap()
		);
		assert_eq!(
			successor.validate_successor(None),
			Err(PersistenceError::StaleGeneration)
		);
		assert_eq!(
			initial.validate_successor(Some(&head)),
			Err(PersistenceError::StaleGeneration)
		);
		for (next_lineage, generation, parent) in [
			(
				SnapshotLineage::from_bytes([2; LINEAGE_SIZE]),
				1,
				head.digest(),
			),
			(lineage, 2, head.digest()),
			(lineage, 1, [0; DIGEST_SIZE]),
		] {
			let invalid =
				ServerSnapshot::encode(&server, next_lineage, generation, parent).unwrap();
			assert_eq!(
				invalid.validate_successor(Some(&head)),
				Err(PersistenceError::StaleGeneration)
			);
		}
		let exhausted = SnapshotHead {
			generation: u64::MAX,
			..head
		};
		assert_eq!(
			initial.validate_successor(Some(&exhausted)),
			Err(PersistenceError::StaleGeneration)
		);
		let invalid_initial =
			ServerSnapshot::encode(&server, lineage, 0, [1; DIGEST_SIZE]).unwrap();
		assert_eq!(
			invalid_initial.validate_successor(None),
			Err(PersistenceError::InvalidSnapshot)
		);
		assert_eq!(
			ServerSnapshot::from_bytes(vec![]).validate_successor(None),
			Err(PersistenceError::InvalidSnapshot)
		);
	}

	#[test]
	fn invalid_signing_seeds_do_not_publish_a_persistent_server() {
		assert!(matches!(
			PersistentServer::create(19, Some(&[0; 31]), Some(&[1; 32]), MemoryStore::default(),),
			Err(PersistenceError::Initialization)
		));
		for length in [0, 31, 33] {
			assert!(matches!(
				PersistentServer::create(
					19,
					Some(&[0; 32]),
					Some(&vec![1; length]),
					MemoryStore::default(),
				),
				Err(PersistenceError::Initialization)
			));
		}
	}

	#[derive(Default)]
	struct MemoryStore {
		snapshot: Option<Vec<u8>>,
		head: Option<SnapshotHead>,
	}

	impl SnapshotStore for MemoryStore {
		fn load(&self) -> Result<Option<ServerSnapshot>, PersistenceError> {
			Ok(self
				.snapshot
				.as_ref()
				.map(|bytes| ServerSnapshot::from_bytes(bytes.clone())))
		}

		fn compare_and_swap(
			&mut self,
			expected: Option<&SnapshotHead>,
			replacement: &ServerSnapshot,
		) -> Result<bool, PersistenceError> {
			if self.head.as_ref() != expected {
				return Ok(false);
			}
			let Ok(replacement_head) = replacement.head() else {
				return Ok(false);
			};
			match expected {
				Some(previous)
					if replacement_head.lineage() != previous.lineage()
						|| previous.generation().checked_add(1)
							!= Some(replacement_head.generation()) =>
				{
					return Ok(false);
				}
				None if replacement_head.generation() != 0 => return Ok(false),
				_ => {}
			}
			self.snapshot = Some(replacement.as_bytes().to_vec());
			self.head = Some(replacement_head);
			Ok(true)
		}
	}

	fn deterministic_persistent_server() -> PersistentServer<MemoryStore> {
		PersistentServer::create_with_lineage(
			7,
			Some(&[0x71; beaconcrypt_crypto::crypto_sign::SEEDBYTES]),
			Some(&[0x75; 32]),
			MemoryStore::default(),
			SnapshotLineage::from_bytes([0x72; LINEAGE_SIZE]),
		)
		.unwrap()
	}

	#[test]
	fn caller_entropy_creation_and_replay_effects_keep_commit_fencing() {
		use crate::auth::TestRng;

		assert!(matches!(
			PersistentServer::create_with_rng(
				7,
				Some(&[9; 32]),
				Some(&[10; 32]),
				MemoryStore::default(),
				&mut TestRng::new(0),
			),
			Err(PersistenceError::Initialization),
		));
		let mut lineage_rng = TestRng::new(1);
		let persistent = PersistentServer::create_with_rng(
			7,
			Some(&[9; 32]),
			Some(&[10; 32]),
			MemoryStore::default(),
			&mut lineage_rng,
		)
		.unwrap();
		assert_eq!(lineage_rng.calls, 1);
		assert_eq!(persistent.head().generation(), 0);
		assert_eq!(
			persistent.head().lineage().as_bytes(),
			&core::array::from_fn::<_, 32, _>(|offset| offset as u8 + 1)
		);
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn caller_entropy_acceptance_commits_replay_history_before_token_release() {
		use crate::auth::TestRng;

		let mut rng = TestRng::new(usize::MAX);
		let mut persistent = PersistentServer::create_with_lineage_and_rng(
			7,
			Some(&[9; 32]),
			Some(&[10; 32]),
			MemoryStore::default(),
			SnapshotLineage::from_bytes([11; 32]),
			&mut TestRng::new(0),
		)
		.unwrap();
		let mut beacon = Beacon::try_new_with_rng(
			7,
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
			&mut rng,
		)
		.unwrap();
		let bundle = beacon.get_registration_bundle_with_rng(&mut rng).unwrap();
		let before = persistent.server.serialize_state().unwrap();
		assert!(
			persistent
				.get_shared_secret_with_rng(&bundle, &mut TestRng::new(0))
				.unwrap()
				.is_none()
		);
		assert_eq!(persistent.server.serialize_state().unwrap(), before);
		assert_eq!(persistent.head().generation(), 0);
		assert!(!persistent.is_poisoned());
		let pending = persistent
			.get_shared_secret_with_rng(&bundle, &mut rng)
			.unwrap()
			.unwrap();
		let committed = persistent.head();
		assert_eq!(committed.generation(), 1);
		drop(pending);
		let PersistentServer { store, .. } = persistent;
		let mut restored = PersistentServer::restore(store).unwrap();
		assert_eq!(restored.head().generation(), committed.generation() + 1);
		assert!(
			restored
				.get_shared_secret_with_rng(&bundle, &mut TestRng::new(0))
				.unwrap()
				.is_none()
		);
		assert!(!restored.is_poisoned());
	}

	#[test]
	fn snapshot_head_rejects_short_envelopes_and_accepts_an_empty_payload() {
		for length in 0..HEADER_SIZE {
			assert!(matches!(
				ServerSnapshot::from_bytes(vec![0; length]).head(),
				Err(PersistenceError::InvalidSnapshot)
			));
		}

		let persistent = deterministic_persistent_server();
		let PersistentServer { store, .. } = persistent;
		let mut bytes = store.snapshot.unwrap();
		bytes.truncate(HEADER_SIZE);
		bytes[HEADER_SIZE - 8..HEADER_SIZE].copy_from_slice(&0u64.to_le_bytes());
		assert!(ServerSnapshot::from_bytes(bytes).head().is_ok());
	}

	#[test]
	fn snapshot_head_contains_a_real_content_digest() {
		let persistent = deterministic_persistent_server();
		assert_ne!(persistent.head().digest(), [0; DIGEST_SIZE]);
		assert_ne!(persistent.head().digest(), [1; DIGEST_SIZE]);
	}

	#[test]
	fn fresh_persistent_server_reports_its_configuration() {
		let persistent = deterministic_persistent_server();
		assert!(!persistent.is_poisoned());
		assert_eq!(persistent.server_kid(), 7);
		assert_eq!(
			persistent.mldsa_public_key(),
			crate::auth::MldsaIdentity::from_seed([0x75; 32]).public_key()
		);
	}

	#[test]
	fn snapshot_v4_preserves_server_identity_and_rejects_previous_versions() {
		let persistent = deterministic_persistent_server();
		let public_key = persistent.mldsa_public_key();
		let snapshot = persistent.snapshot().unwrap();
		assert_eq!(
			&snapshot.as_bytes()[SNAPSHOT_MAGIC.len()..SNAPSHOT_MAGIC.len() + 2],
			&4u16.to_le_bytes()
		);
		for version in [0u16, 1, 2, 3, 5, u16::MAX] {
			let mut bytes = snapshot.as_bytes().to_vec();
			bytes[SNAPSHOT_MAGIC.len()..SNAPSHOT_MAGIC.len() + 2]
				.copy_from_slice(&version.to_le_bytes());
			let incompatible = ServerSnapshot::from_bytes(bytes);
			assert!(matches!(
				incompatible.decode(),
				Err(PersistenceError::InvalidSnapshot)
			));
		}
		let PersistentServer { store, .. } = persistent;
		let restored = PersistentServer::restore(store).unwrap();
		assert_eq!(restored.mldsa_public_key(), public_key);
	}

	#[test]
	fn persistence_errors_have_stable_messages() {
		let cases = [
			(PersistenceError::MissingSnapshot, "snapshot store is empty"),
			(
				PersistenceError::Storage,
				"snapshot storage operation failed",
			),
			(
				PersistenceError::CommitUnknown,
				"snapshot commit outcome is unknown",
			),
			(PersistenceError::InvalidSnapshot, "invalid server snapshot"),
			(
				PersistenceError::NonCanonicalSnapshot,
				"non-canonical server snapshot payload",
			),
			(
				PersistenceError::StaleGeneration,
				"snapshot generation compare-and-swap failed",
			),
			(
				PersistenceError::GenerationExhausted,
				"snapshot generation exhausted",
			),
			(
				PersistenceError::Encoding,
				"server snapshot encoding failed",
			),
			(
				PersistenceError::OutputEncoding,
				"receive output encoding failed after commit",
			),
			(
				PersistenceError::Initialization,
				"failed to initialize snapshot dependencies",
			),
			(
				PersistenceError::Digest,
				"failed to compute snapshot identity digest",
			),
			(
				PersistenceError::Poisoned,
				"persistent server is poisoned after a failed commit",
			),
		];
		for (error, expected) in cases {
			assert_eq!(error.to_string(), expected);
		}
	}

	#[test]
	fn changed_state_is_committed_even_when_the_operation_returns_none() {
		let mut persistent = PersistentServer::create_with_lineage(
			7,
			Some(&[0x71; beaconcrypt_crypto::crypto_sign::SEEDBYTES]),
			Some(&[0x75; 32]),
			MemoryStore::default(),
			SnapshotLineage::from_bytes([0x72; LINEAGE_SIZE]),
		)
		.unwrap();
		let previous = persistent.head();

		let output = persistent
			.commit(|server| {
				server.set_identity_kid(6);
				None::<()>
			})
			.unwrap();
		assert!(output.is_none());
		assert_eq!(persistent.head.generation(), previous.generation() + 1);

		let PersistentServer { store, .. } = persistent;
		let restored = PersistentServer::restore(store).unwrap();
		assert_eq!(restored.identity_key_kid(), 6);
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn consumed_send_without_output_is_committed_and_survives_restore() {
		use crate::{Beacon, ProviderBeacon};

		let mut persistent = deterministic_persistent_server();
		let mut beacon = Beacon::new(
			7,
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let request = beacon.get_registration_bundle().unwrap();
		let pending = persistent.get_shared_secret(&request).unwrap().unwrap();
		let response = persistent
			.build_registration_response(pending, None)
			.unwrap()
			.unwrap();
		beacon.finish_registration(&response.serialized).unwrap();
		let head = persistent.head();
		let previous_sequence = persistent
			.ratchet_status(response.kid)
			.unwrap()
			.send_sequence();
		let withheld = persistent
			.commit_send(|server| {
				// Model an operation whose consumed key yields no caller-visible output.
				let _output = server.encrypt_message(b"withheld", response.kid).unwrap();
				SendOutcome::<Encrypted>::ConsumedWithoutOutput
			})
			.unwrap();
		assert!(matches!(withheld, SendOutcome::ConsumedWithoutOutput));
		assert_eq!(persistent.head().generation(), head.generation() + 1);
		let PersistentServer { store, .. } = persistent;
		let mut restored = PersistentServer::restore(store).unwrap();
		assert_eq!(
			restored
				.ratchet_status(response.kid)
				.unwrap()
				.send_sequence(),
			previous_sequence + 1
		);
		let next = restored
			.encrypt_message(b"next", response.kid)
			.unwrap()
			.unwrap();
		assert_eq!(next.seq, previous_sequence + 2);
		assert_eq!(beacon.decrypt_message(&next).unwrap().plaintext, b"next");
	}

	#[test]
	fn panicking_operation_leaves_the_live_owner_poisoned() {
		let mut persistent = PersistentServer::create_with_lineage(
			7,
			Some(&[0x73; beaconcrypt_crypto::crypto_sign::SEEDBYTES]),
			Some(&[0x76; 32]),
			MemoryStore::default(),
			SnapshotLineage::from_bytes([0x74; LINEAGE_SIZE]),
		)
		.unwrap();
		let committed_head = persistent.head();

		let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
			persistent.commit::<()>(|server| {
				server.set_identity_kid(6);
				panic!("injected operation panic");
			})
		}));
		assert!(panic.is_err());
		assert!(persistent.is_poisoned());
		assert_eq!(persistent.head(), committed_head);
		assert!(matches!(
			persistent.commit(|_| ()),
			Err(PersistenceError::Poisoned)
		));
	}

	#[test]
	fn rejected_receive_needs_no_successor_generation_and_clears_poison() {
		let mut persistent = deterministic_persistent_server();
		persistent.head.generation = u64::MAX;
		let entry_head = persistent.head();

		let transition = persistent
			.commit_receive(|_| ReceiveTransition::<()>::Rejected)
			.unwrap();
		assert!(matches!(transition, ReceiveTransition::Rejected));
		assert_eq!(persistent.head(), entry_head);
		assert!(!persistent.is_poisoned());
	}

	#[test]
	fn panicking_receive_operation_leaves_the_live_owner_poisoned() {
		let mut persistent = deterministic_persistent_server();
		let committed_head = persistent.head();

		let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
			persistent.commit_receive::<()>(|_| panic!("injected receive panic"))
		}));
		assert!(panic.is_err());
		assert!(persistent.is_poisoned());
		assert_eq!(persistent.head(), committed_head);
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn poisoned_owner_accessors_report_only_committed_state() {
		let mut persistent = deterministic_persistent_server();
		let committed_kid = persistent.server_kid();
		let mut beacon = Beacon::new(
			committed_kid,
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let bundle = beacon.get_registration_bundle().unwrap();
		let registration = persistent.get_shared_secret(&bundle).unwrap().unwrap();
		// Another owner has advanced the store, so completion's CAS conflicts.
		persistent.store.head = None;
		assert!(matches!(
			persistent.build_registration_response(registration, Some(b"withheld")),
			Err(PersistenceError::StaleGeneration)
		));
		assert!(persistent.is_poisoned());
		let tentative = committed_kid + 1;
		assert!(persistent.server.pk_by_kid(tentative).is_some());
		assert_eq!(persistent.server_kid(), committed_kid);
		assert!(persistent.pk_by_kid(tentative).is_none());
		assert!(persistent.ratchet_status(tentative).is_none());
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn committed_registration_advances_reported_server_kid() {
		let mut persistent = deterministic_persistent_server();
		let committed_kid = persistent.server_kid();
		let mut beacon = Beacon::new(
			committed_kid,
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let bundle = beacon.get_registration_bundle().unwrap();
		let registration = persistent.get_shared_secret(&bundle).unwrap().unwrap();
		let response = persistent
			.build_registration_response(registration, Some(b"committed"))
			.unwrap()
			.unwrap();
		assert_eq!(persistent.server_kid(), response.kid);
		assert!(persistent.pk_by_kid(response.kid).is_some());
		let restored = PersistentServer::restore(persistent.store).unwrap();
		assert_eq!(restored.server_kid(), response.kid);
		assert!(restored.ratchet_status(response.kid).is_some());
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn rejected_future_receive_preserves_complete_live_server_and_snapshot() {
		let mut persistent = deterministic_persistent_server();
		let mut beacon = Beacon::new(
			persistent.server_kid(),
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let phase_1 = beacon.get_registration_bundle().unwrap();
		let registration = persistent.get_shared_secret(&phase_1).unwrap().unwrap();
		let response = persistent
			.build_registration_response(registration, Some(b"registration"))
			.unwrap()
			.unwrap();
		beacon.finish_registration(&response.serialized).unwrap();
		let _first = beacon.encrypt_message(b"first").unwrap();
		let _second = beacon.encrypt_message(b"second").unwrap();
		let third = beacon.encrypt_message(b"third").unwrap();

		let frame = beaconcrypt_parse::decode_frame(&third.ciphertext).unwrap();
		let mut ciphertext = frame.cipher_text.to_vec();
		ciphertext[0] ^= 1;
		let rejected = crate::wire::encode_frame(beaconcrypt_parse::CryptoFrame {
			seq: frame.seq,
			key_id: frame.key_id,
			cipher_text: &ciphertext,
		})
		.unwrap();

		let live = persistent.server.serialize_state().unwrap();
		let head = persistent.head();
		let snapshot = persistent.store.snapshot.clone();
		assert!(persistent.decrypt_message(&rejected).unwrap().is_none());
		assert_eq!(persistent.server.serialize_state().unwrap(), live);
		assert_eq!(persistent.head(), head);
		assert_eq!(persistent.store.snapshot, snapshot);
		assert!(!persistent.is_poisoned());
		assert_eq!(
			persistent
				.decrypt_message(&third)
				.unwrap()
				.unwrap()
				.plaintext,
			b"third"
		);
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn full_v3_receive_cache_restores_and_makes_forward_progress() {
		let mut persistent = deterministic_persistent_server();
		let mut beacon = Beacon::new(
			persistent.server_kid(),
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let phase_1 = beacon.get_registration_bundle().unwrap();
		let registration = persistent.get_shared_secret(&phase_1).unwrap().unwrap();
		let response = persistent
			.build_registration_response(registration, Some(b"registration"))
			.unwrap()
			.unwrap();
		beacon.finish_registration(&response.serialized).unwrap();
		let frames = (1..=RATCHET_MAX_GAP + 1)
			.map(|sequence| {
				let plaintext = format!("cached message {sequence}").into_bytes();
				let frame = beacon.encrypt_message(&plaintext).unwrap();
				assert_eq!(frame.seq, sequence);
				(plaintext, frame)
			})
			.collect::<Vec<_>>();

		assert_eq!(
			persistent
				.commit(|server| server.ratchet_recv_until(RATCHET_MAX_GAP, response.kid))
				.unwrap(),
			Some(RATCHET_MAX_GAP)
		);
		assert_eq!(
			persistent
				.ratchet_status(response.kid)
				.unwrap()
				.receive_cache_len(),
			RATCHET_MAX_GAP as u8
		);
		let snapshot = persistent.store.snapshot.as_ref().unwrap();
		assert_eq!(
			u16::from_le_bytes(
				snapshot[SNAPSHOT_MAGIC.len()..SNAPSHOT_MAGIC.len() + 2]
					.try_into()
					.unwrap()
			),
			SNAPSHOT_VERSION
		);

		let PersistentServer { store, .. } = persistent;
		let mut restored = PersistentServer::restore(store).unwrap();
		let full_state = restored.head();
		let full_snapshot = restored.store.snapshot.clone();
		let target = &frames[RATCHET_MAX_GAP as usize - 1].1;
		let frame = beaconcrypt_parse::decode_frame(&target.ciphertext).unwrap();
		let mut ciphertext = frame.cipher_text.to_vec();
		ciphertext[0] ^= 1;
		let rejected = crate::wire::encode_frame(beaconcrypt_parse::CryptoFrame {
			seq: frame.seq,
			key_id: frame.key_id,
			cipher_text: &ciphertext,
		})
		.unwrap();

		assert!(restored.decrypt_message(&rejected).unwrap().is_none());
		assert_eq!(restored.head(), full_state);
		assert_eq!(restored.store.snapshot, full_snapshot);
		assert_eq!(
			restored
				.ratchet_status(response.kid)
				.unwrap()
				.receive_cache_len(),
			RATCHET_MAX_GAP as u8
		);
		let future = &frames[RATCHET_MAX_GAP as usize];
		assert_eq!(
			restored
				.decrypt_message(&future.1)
				.unwrap()
				.unwrap()
				.plaintext,
			future.0
		);
		assert_ne!(restored.head(), full_state);
		assert_eq!(
			restored
				.ratchet_status(response.kid)
				.unwrap()
				.receive_cache_len(),
			RATCHET_MAX_GAP as u8
		);

		let cached = &frames[RATCHET_MAX_GAP as usize - 1];
		assert_eq!(
			restored
				.decrypt_message(&cached.1)
				.unwrap()
				.unwrap()
				.plaintext,
			cached.0
		);
		let after_cached = restored.head();
		assert!(restored.decrypt_message(&future.1).unwrap().is_none());
		assert_eq!(restored.head(), after_cached);
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn eviction_from_a_full_receive_cache_is_durable() {
		let mut persistent = deterministic_persistent_server();
		let mut beacon = Beacon::new(
			persistent.server_kid(),
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let phase_1 = beacon.get_registration_bundle().unwrap();
		let registration = persistent.get_shared_secret(&phase_1).unwrap().unwrap();
		let response = persistent
			.build_registration_response(registration, Some(b"registration"))
			.unwrap()
			.unwrap();
		beacon.finish_registration(&response.serialized).unwrap();
		let frames = (1..=RATCHET_MAX_GAP + 3)
			.map(|sequence| {
				let plaintext = format!("lossy message {sequence}").into_bytes();
				(
					plaintext.clone(),
					beacon.encrypt_message(&plaintext).unwrap(),
				)
			})
			.collect::<Vec<_>>();
		let open = |server: &mut PersistentServer<_>, index: usize| {
			server
				.decrypt_message(&frames[index].1.ciphertext)
				.unwrap()
				.map(|decrypted| decrypted.plaintext)
		};

		// Fifty frames are lost, filling the cache; then one more frame is lost.
		let full = RATCHET_MAX_GAP as usize;
		assert_eq!(open(&mut persistent, full), Some(frames[full].0.clone()));
		assert_eq!(
			open(&mut persistent, full + 2),
			Some(frames[full + 2].0.clone())
		);
		let status = persistent.ratchet_status(response.kid).unwrap();
		assert_eq!(status.receive_sequence(), RATCHET_MAX_GAP + 3);
		assert_eq!(status.receive_cache_len(), RATCHET_MAX_GAP as u8);

		let PersistentServer { store, .. } = persistent;
		let mut restored = PersistentServer::restore(store).unwrap();
		let head = restored.head();
		assert_eq!(open(&mut restored, 0), None);
		assert_eq!(restored.head(), head);
		for index in [1, full - 1, full + 1] {
			assert_eq!(open(&mut restored, index), Some(frames[index].0.clone()));
		}
		assert_eq!(
			restored
				.ratchet_status(response.kid)
				.unwrap()
				.receive_cache_len(),
			RATCHET_MAX_GAP as u8 - 3
		);
	}

	#[cfg(feature = "beacon")]
	#[test]
	fn post_commit_output_failures_do_not_poison_or_undo_receives() {
		let mut persistent = deterministic_persistent_server();
		let mut beacon = Beacon::new(
			persistent.server_kid(),
			persistent.identity_pk().as_bytes(),
			&persistent.mldsa_public_key(),
		);
		let phase_1 = beacon.get_registration_bundle().unwrap();
		let registration = persistent.get_shared_secret(&phase_1).unwrap().unwrap();
		let response = persistent
			.build_registration_response(registration, Some(b"registration"))
			.unwrap()
			.unwrap();
		beacon.finish_registration(&response.serialized).unwrap();
		let update_frame = beacon.encrypt_message(b"update durably consumed").unwrap();
		let json_frame = beacon.encrypt_message(b"JSON durably consumed").unwrap();
		let previous = persistent.head();

		let projected: Result<Option<()>, PersistenceError> =
			persistent.receive_and_project(&update_frame, |_, _| {
				Err(<serde_json::Error as serde::ser::Error>::custom(
					"injected update capture failure",
				))
			});
		assert_eq!(projected, Err(PersistenceError::OutputEncoding));
		assert_eq!(persistent.head().generation(), previous.generation() + 1);
		assert!(!persistent.is_poisoned());
		let update_committed = persistent.head();
		assert!(persistent.decrypt_message(&update_frame).unwrap().is_none());
		assert_eq!(persistent.head(), update_committed);

		let projected: Result<Option<()>, PersistenceError> =
			persistent.receive_and_project(&json_frame, |server, decrypted| {
				let _update = server.try_receive_update(decrypted)?;
				Err(<serde_json::Error as serde::ser::Error>::custom(
					"injected JSON rendering failure",
				))
			});
		assert_eq!(projected, Err(PersistenceError::OutputEncoding));
		assert_eq!(
			persistent.head().generation(),
			update_committed.generation() + 1
		);
		assert!(!persistent.is_poisoned());
		let committed = persistent.head();
		assert!(persistent.decrypt_message(&json_frame).unwrap().is_none());
		assert_eq!(persistent.head(), committed);
		assert!(!persistent.is_poisoned());

		let PersistentServer { store, .. } = persistent;
		let mut restored = PersistentServer::restore(store).unwrap();
		let restored_head = restored.head();
		assert!(restored.decrypt_message(&update_frame).unwrap().is_none());
		assert!(restored.decrypt_message(&json_frame).unwrap().is_none());
		assert_eq!(restored.head(), restored_head);
		assert!(!restored.is_poisoned());
	}
}
