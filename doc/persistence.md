# Overview

Beaconcrypt supports per-peer database rows and complete server snapshots. Both let a server resume established sessions after a restart.

Persisted state contains identity seeds, ratchet chains and skipped message keys in plaintext. Applications must protect the database, WAL, replicas and backups as secret data. Storage must provide integrity, provenance, freshness, durability and coordination between writers; beaconcrypt's format checks and unkeyed digests do not authenticate stored state or detect a stale backup. Each server lineage must have one authoritative store and must never be made current in independent stores.

Compromise of persisted state exposes its retained keys and their descendants. Keeping old snapshots or backups therefore extends the compromise window, but a current snapshot does not recover earlier message keys that have already been erased. The [threat model](threat_model.md) excludes compromise of the server execution environment.

# Usage

Applications with a database can use `RowServer<S>` and the database-independent `RowStore` interface described below. `PersistentServer<S>` and the binding snapshot constructors remain available for applications that want a complete checkpoint. Row storage and snapshot storage are separate formats and ownership models; a row server never reconstructs the complete peer map for a message operation.

## Database row API

`RowServer` retains immutable identity keys and an application-supplied store. Each message operation reads one peer row inside a database transaction, executes the existing ratchet transition, and saves only that peer when its state changes. The peer includes its Ed25519 public key, session transcript hash, both ratchet chains, counters, and bounded skipped-key cache. Peer state is discarded after every operation. Different handles can operate on the same lineage through separate connections to the same authoritative database; no global generation is updated for ordinary messages. `open` loads only the immutable identity row and performs no activation write.

The library has no database driver dependency. An application implements these interfaces using its own connection or pool:

```rust
pub trait RowTransaction {
    fn load(&mut self, key: &[u8]) -> Result<Option<Vec<u8>>, RowError>;
    fn store(&mut self, key: &[u8], value: &[u8]) -> Result<(), RowError>;
    // Default: load and compare. Optimistic stores may stage this condition.
    fn expect(&mut self, key: &[u8], expected: Option<&[u8]>) -> Result<(), RowError>;
}

pub trait RowStore {
    fn transaction(
        &mut self,
        operation: &mut dyn FnMut(&mut dyn RowTransaction) -> Result<(), RowError>,
    ) -> Result<(), RowError>;
}

let mut server = RowServer::create(server_kid, Some(&ed25519_seed), Some(&mldsa_seed), store, lineage)?;
let response = server.register_beacon(registration, Some(initial_message))?;
let plaintext = server.decrypt_message(frame)?;
let ciphertext = server.encrypt_message(message, peer_kid)?;
// Another worker/restart supplies a new connection to the same authoritative database.
let server = RowServer::open(another_store, lineage)?;
```

The row and cached-row APIs also support `no_std + alloc`. Use `RowServer::create_with_rng`, `CachedRowServer::create_with_rng`, `register_beacon_with_rng`, and `RowSession::accept_registration_with_rng` with a caller-supplied `TryCryptoRng`. The convenience constructors and registration methods without an RNG require the `std` feature and use operating-system entropy. Opening existing rows and processing established-peer messages require no fresh entropy.

`transaction` invokes the callback exactly once, rolls back on its error, and returns success only after the outer transaction commits durably. Do not retry the callback or return success for a savepoint whose enclosing transaction can still roll back. Use serializable isolation with conflict detection, or equivalent locking and conditional insertion that protects every read, including absent rows. A normal read followed by an unconditional upsert at read-committed isolation is insufficient: two workers could both accept an absent replay marker or overwrite the same peer predecessor. A serialization failure is an error for this attempt; a new message attempt reloads current state. Database errors must not be mapped to missing rows.

The following logical records use opaque byte keys and versioned byte values:

| Record | Scope | Write behaviour |
| --- | --- | --- |
| Identity | One per lineage | Created once; includes both identity seeds |
| Allocator | One per lineage | Updated with the new peer at registration completion |
| Peer | One per assigned peer ID and lineage | Replaced only for that peer's state-changing operation |
| Consumed registration | One per accepted registration ID and lineage | Inserted once and retained permanently |

Keys and values must be stored byte-for-byte, for example in binary columns. Row values use format version 2 and bind their complete storage key, generation, and identity digest; version 1 is rejected without migration. Each peer includes its exact 64-byte session transcript hash and a validated receive cache. Generations are storage revisions, not protocol sequence numbers: a cached receive can remove a key without advancing the receive counter.

Registration deliberately uses two transactions. The first commits the consumed registration marker before the pending cryptographic material can be used to build a response. The second reads the allocator, checks the next peer ID is absent, constructs the response, and atomically writes the allocator and new peer. A dropped pending attempt, failed response, transaction conflict, or crash does not remove the first marker. A rejected or interrupted registration therefore needs a fresh beacon registration attempt. Ordinary messages never read the allocator or replay history.

Registration authenticates the request before database access and rejects recorded replays before agreement or fresh entropy. Entropy failure before acceptance inserts no marker. The acceptance transaction must protect its absent-marker check through commit.

An authentic receive commits consumption before releasing plaintext. A rejected receive writes no row. Send failure after key consumption still saves the advanced chain. On a database error, including a lost commit acknowledgement, the method releases no output; the handle remains usable and its next attempt reloads authoritative state. The convenience methods commit only cryptographic state, so a crash after commit can still lose result delivery. Applications needing a durable result use the composition API below.

The [SQLite example](../beaconcrypt/examples/sqlite/main.rs) implements the storage interface in application code. Run it with `cargo run -p beaconcrypt --example sqlite -- /path/to/server.sqlite`. SQLite uses a database-wide writer lock; a database with row locking can let unrelated peers commit independently through the same interface.

Row storage creates new lineages; snapshot import is unsupported, and `RatchetSnapshot` values cannot be activated as peers. Do not bypass this restriction by reimplementing private row encodings or making the same lineage authoritative in both storage formats.

## Cached row API

`CachedRowServer<S>` adds a bounded cache of decoded peers while using the same `RowStore`, row format, and transaction composition as `RowServer<S>`. Construct it with `CachedRowServer::create(..., store, lineage, cache_capacity)` or `CachedRowServer::open(store, lineage, cache_capacity)`, or wrap an existing row server with `CachedRowServer::from_server(server, cache_capacity)`. Opening reads only identity state; peers enter the cache after successful message transactions. `into_server` drops the cache and returns an uncached handle. Capacity zero disables caching. Capacity is a peer count, not a byte budget; entries include bounded skipped-key state. The cache allocates entries as needed and evicts the smallest resident peer ID when full, without access-order tracking.

A cache hit supplies the exact previously committed peer bytes to `RowTransaction::expect`, applies the transition to the decoded peer, and stages only the changed row. The default expectation implementation loads and compares the row, so existing adapters remain compatible and avoid repeated peer decoding. An optimistic adapter may instead record the expected bytes locally and validate them atomically with all other reads, absent-row observations, and writes at durable commit. This can eliminate the separate database fetch on a warm message operation. It does not eliminate authoritative database validation. Read-only operations, including replay and authentication rejection, must validate their expectations too. A conditional update of only the changed peer is insufficient for a transaction that also reads application authorization or request receipts.

Tentative peer state enters the cache only after confirmed outer commit. Conflicts, callback failures, storage errors, and uncertain commits release no output and clear the entire cache; the next attempt reloads authoritative state. Callbacks are never retried internally. `clear_cache` drops local peers without modifying storage, and `cache_capacity` and `cached_peer_count` report cache configuration and occupancy. Registration retains the existing two-phase protocol and does not populate the cache. Independent cached and uncached handles can share an authoritative store provided every writer follows its transaction contract.

The [optimistic SQLite adapter](../beaconcrypt/examples/sqlite/optimistic.rs) demonstrates buffered reads and writes validated under the final database write lock. The [PostgreSQL example](../beaconcrypt/examples/persistence_bench/postgres.rs) validates expectations and commits replacements in one database call. Its locking protocol must be followed by every writer. Neither adapter is a library dependency.

## Composing application transactions

`RowServer::transaction` runs an application callback with a temporary `RowSession` and releases its return value only after the same durable outer transaction commits. The session exposes `load_application` and `store_application` for opaque application records in a separate namespace bound to the server lineage. It also exposes `encrypt_message` and `decrypt_message`, permitting zero or one native attempt per callback. A cached-result lookup can therefore finish without advancing a ratchet. A fresh request can validate authorization and its input fingerprint, perform cryptography, and store the exact application response and associated metadata together with the peer update.

Native session methods return a `RowTransition` with `message` and `changed`. Its optional `RowMessage` exposes only bytes, authenticated peer ID, and sequence through read-only accessors; its owned buffer is wiped on drop. `changed` distinguishes an ordinary rejection from a failed send that consumed a key. A storage/native error, wrong-phase method, or second native attempt makes the session fail permanently; swallowing the error in the callback cannot publish partial work. Application values distinguish absence from a present empty byte string.

Transaction callbacks are trusted application code. They may save pending plaintext or ciphertext inside the transaction, but must not send it, acknowledge delivery, or perform irreversible external work before the outer call succeeds. The library wipes its pending buffers on failure; applications remain responsible for copies they make.

Registration composition uses `RowServer::registration_transaction` with acceptance and completion callbacks. Both receive a session with application-row access. The acceptance callback can return `RowRegistrationDecision::Return(result)` for a cached or terminal application result, or call `accept_registration` and return `Continue(context)` after staging an application-owned incomplete receipt. Only a confirmed first commit permits the library's private pending token to reach the completion transaction. The completion callback can recheck authorization, call `complete_registration`, and atomically store its exact reply and session mapping with the allocator and peer. It may instead commit an application-owned terminal result without completing cryptography. No pending token is exported or persisted.

`RowRegistrationError` identifies the failed phase. A completion-phase error means acceptance was already confirmed committed; an acceptance-phase error may include an uncertain first commit. A crash between phases leaves the accepted marker and any application incomplete receipt. After uncertainty, inspect authoritative receipts rather than repeating cryptography for an already accepted request. Keep tombstones when result payloads expire. Request identifiers, authorization, retention and delivery policy are application-defined.

## Database row bindings

Python exposes `BeaconCryptRowServer` and a separate `RowPersistenceError`. Supply a database object with `begin()`, `load(key) -> bytes | None`, `store(key, value)`, `commit()`, and `rollback()` methods. Methods other than `load` return `None`; failures must raise an exception. `begin` starts the outer transaction, `commit` durably completes it, and `rollback` must safely clean up after a begin, operation or commit failure, including when no transaction is active. The original callback exception is retained as `__cause__`. The [Python row tests](../tests/test_row_persistence.py) contain a complete file-backed `sqlite3` adapter.

```python
from beaconcrypt import BeaconCryptRowServer

server = BeaconCryptRowServer.create(server_kid, ed25519_seed, mldsa_seed, database, lineage)
response = server.register_beacon(registration, initial_message)
ciphertext = server.encrypt_to_beacon(message, response.key_id())
server.close()
server = BeaconCryptRowServer.open(another_database_connection, lineage)
plaintext = server.decrypt_beacon_message(frame)
```

Go exposes `RowStore` with `Begin() error`, `Load(key []byte) ([]byte, error)`, `Store(key, value []byte) error`, `Commit() error`, and `Rollback() error`. An absent row is `nil, nil`, and a database failure is an error. `NewRowServer(kid, seed, mldsaSeed, store, lineage)` creates the namespace; `OpenRowServer(store, lineage)` opens it. Handles provide `IdentityPK`, `MLDSAPublicKey`, `RegisterBeacon`, `EncryptToBeacon`, `DecryptBeaconMessage`, and `Close`. Operations use the existing `PersistenceError` status codes; callback failures carry `StatusStorage` and their original error as `Cause`. Calls on one Go handle are serialized. Use separate handles and transaction connections for independent concurrent workers. The WASM backend currently supports snapshot storage only; its row constructors return `ErrPersistenceUnsupported` without calling the store.

Use metadata-bearing methods when authorizing the authenticated peer or tracking the consumed sequence. Go's `EncryptToBeaconWithMetadata` and `DecryptBeaconMessageWithMetadata` return `*RowMessage` with `Data`, `KeyID`, and `Seq`. Python's `encrypt_to_beacon_with_metadata` and `decrypt_beacon_message_with_metadata` return an immutable `RowMessage` with `data`, `key_id`, and `seq` properties. C's `beaconcrypt_row_server_encrypt_with_metadata` and `beaconcrypt_row_server_decrypt_with_metadata` return `beaconcrypt_RowMessageBuffer` with `data`, `key_id`, and `seq`; free its data buffer with `beaconcrypt_free_buffer`. Metadata describes the consumed key, so receiving an older cached key returns its original sequence. These methods release metadata and bytes together after commit and expose no ratchet snapshot.

C exposes `beaconcrypt_row_server_create`, `beaconcrypt_row_server_open`, and `beaconcrypt_row_server_free` with a separate opaque `RowServerHandle`. `RowStoreCallbacks` supplies `begin`, `load`, `store`, `commit`, `rollback`, and optional `destroy` callbacks. The load callback returns `0` for absence, `1` after calling its borrowed sink exactly once, or `-1` for a storage error. The other fallible callbacks return a Boolean success flag. Constructors consume the callback context immediately; `destroy` runs exactly once on construction failure or handle destruction. Read operation status with `beaconcrypt_row_server_last_status`; `ROW_STATUS_STORAGE` denotes a database callback failure or uncertain commit. A row-encoding failure uses `STATUS_ENCODING` and occurs before commit; Python reports its code as `encoding`. Other codes retain their snapshot equivalents: missing identity uses `STATUS_MISSING_SNAPSHOT`, invalid row uses `STATUS_INVALID_SNAPSHOT`, and conflict uses `STATUS_STALE_GENERATION`. All calls on one C handle must be serialized, and callbacks must not reenter it or retain borrowed pointers. Release returned buffers with `beaconcrypt_free_buffer`.

Rejected messages return `None` in Python, `ErrCrypto` in Go, or empty output with `STATUS_REJECTED` in C. See [registration payload presence](#registration-payload-presence) for the distinction between an omitted and an empty initial payload.

### Optional decoded-peer caching

Cached handles use the same row operations and transaction rules. C provides `beaconcrypt_cached_row_server_create` and `beaconcrypt_cached_row_server_open`, returning the existing handle type. `beaconcrypt_CachedRowStoreCallbacks` contains `RowStoreCallbacks` plus an optional expectation callback. Go provides `NewCachedRowServer(..., store, lineage, cacheCapacity)` and `OpenCachedRowServer(store, lineage, cacheCapacity)` returning a `CachedRowServer` with all `RowServer` methods. Python provides `BeaconCryptCachedRowServer.create(..., store, lineage_bytes, cache_capacity)` and `.open(store, lineage_bytes, cache_capacity)` with inherited row methods.

A warm peer must still validate its exact predecessor in the current transaction. The optional expectation hook can either check under the transaction's lock or stage an exact-value condition for atomic validation at commit. C's callback receives an explicit presence flag and returns 1 for accepted/staged, 0 for conflict, or -1 for a storage failure. Go's optional `CachedRowStore` interface adds `Expect(key, expected []byte) error`: nil means expected absence, non-nil empty means a present empty value, and `ErrRowConflict` identifies mismatch. Python's optional `expect(key, expected)` receives bytes or `None`, returns `None` or `True` for accepted/staged and `False` for conflict, and raises for storage failures. Missing expectation support uses the ordinary load callback and compares exact bytes; it still avoids repeated decoding. This extension imposes no database driver or RPC transaction protocol.

If an expectation is checked only at commit, C's existing boolean `commit` callback reports any failure as `ROW_STATUS_STORAGE`, including a definitive conflict; it cannot distinguish conflict from an uncertain commit. A conflict returned directly by `expect` uses the conflict status. Go retains the original commit error as `PersistenceError.Cause` (and through `errors.Is`), and Python retains the original commit exception as `__cause__`. In all cases the operation releases no result and clears its local cache.

Cache capacity/count/clear methods are available as Go `CacheCapacity`, `CachedPeerCount`, and `ClearCache`; Python `cache_capacity`, `cached_peer_count`, and `clear_cache`; and C `beaconcrypt_row_server_cache_capacity`, `beaconcrypt_row_server_cached_peer_count`, and `beaconcrypt_row_server_clear_cache`. Clearing drops only local cached peers and does not modify the database. The no-CGO/WASM backend reports `ErrPersistenceUnsupported` from cached constructors, as it does for uncached row constructors.

### Composing application transactions

Go exposes `server.Transaction(func(*RowSession) ([]byte, error))`; Python exposes `server.transaction(callback)` where the callback receives a `RowSession` and returns `bytes`; C exposes `beaconcrypt_row_server_transaction` with a callback and copied result sink. Each implements the [application transaction contract](#composing-application-transactions), including release of its result only after durable commit. An empty result is valid.

Session `Load`/`load` and `Store`/`store` address application keys isolated from beaconcrypt's native records. An absent value is Go `nil`, Python `None`, or a null C buffer with `STATUS_REJECTED`; a present empty value is a non-nil empty slice, `b""`, or a non-null zero-length C buffer. Native encrypt/decrypt session methods return `RowTransition` containing an optional `RowMessage` and `Changed`/`changed`. The C equivalent is `beaconcrypt_RowTransitionBuffer`. A transition can change native state without producing a message. Each session allows zero or one attempted native operation, including rejection; a native or storage method error aborts the transaction even if the application catches it.

Use sessions synchronously on the callback thread or goroutine; do not share them with concurrent work. C session pointers and sinks must not escape the callback; Go and Python wrappers reject calls after callback return. Recursive session calls are rejected, and Go rejects overlapping session calls. Do not reenter the owning server from any callback; its Go mutex remains held, while Python rejects a second mutable borrow.

Registration uses `RegistrationTransaction` in Go, `registration_transaction` in Python, and `beaconcrypt_row_server_registration_transaction` in C. The acceptance callback can return a cached application result, or call `AcceptRegistration`/`accept_registration`, stage an incomplete application record, and choose to continue with opaque context bytes. Go returns `RowRegistrationDecision{Continue: true, Data: context}` or `{Data: result}`; Python returns `RowRegistrationDecision.continue_registration(context)` or `.return_result(result)`; C returns 1 or 0 and invokes its sink exactly once. Completion runs only after the first transaction is durably confirmed. It receives the application context, revalidates application authorization, invokes `CompleteRegistration`/`complete_registration`, and saves its exact response and routing metadata in the second transaction.

A completion failure retains the first transaction's replay marker and application rows. Go's `RowRegistrationError.Phase`, Python's `RowRegistrationError.phase`, and C's phase output distinguish acceptance from completion errors. Completion means acceptance definitely committed; either failed phase can still have an uncertain commit outcome. Inspect authoritative application records to distinguish a completed result from an accepted incomplete operation. The library retains no resumable pending registration token after the call. Callback errors remain the original Go error or Python exception cause; panics in Go callbacks become errors. Generic session misuse has `StatusInvalidSession`/`ROW_STATUS_INVALID_SESSION` or Python code `invalid_session`.

The [Go composition tests](../go/row_session_cgo_test.go) and [Python database composition tests](../tests/test_row_transactions.py) provide examples of result recovery, rollback and registration phase handling.

## Explicit send outcomes

Rust's `encrypt_message_outcome` returns `SendOutcome<T>`: `Rejected` leaves the ratchet unchanged, `Sent(value)` produces a message and advances the ratchet, and `ConsumedWithoutOutput` advances the ratchet without producing a message. Server state-update and JSON variants use the corresponding `_outcome` methods. Empty plaintext and an unknown peer are ordinary unchanged rejections. A failure after allocating a send key can consume that key; callers must retain the resulting state even without a message.

`PersistentServer`, `RowServer`, and `CachedRowServer` expose the same distinction inside their existing `Result` storage-error boundary. A changed outcome is released only after confirmed durable commit. A conflict, failed write, or unknown commit returns an error without a send outcome or pending message. Snapshot owners follow the poisoning and restoration rules below; row owners reload authoritative state on their next attempt. These APIs do not provide durable delivery of a successfully returned message.

Go provides `EncryptToBeaconOutcome`, `EncryptToServerOutcome`, `EncryptAndUpdateOutcome`, and `EncryptAndUpdateJSONOutcome`, returning `(*SendResult, error)`. `SendResult.Outcome` is `SendRejected`, `SendSent`, or `SendConsumedWithoutOutput`; `Changed()` reports whether the send consumed a key. Python uses matching snake-case `_outcome` methods and a `SendResult` with `outcome`, `changed`, `value`, `key_id`, and `seq`. C adds `_outcome` functions returning `beaconcrypt_SendResult`; `status` reports operational errors and `outcome` uses the `SEND_OUTCOME_*` constants. Only a successful `Sent` result contains data, state observations, or routing metadata. Existing send methods and C layouts remain available with their legacy return conventions.

## Registration payload presence

Omitting the initial application payload selects the protocol witness: Rust `None`, Python `None`, Go `nil`, or a null C pointer with length zero. Supplying an empty payload is distinct: Rust `Some(&[])`, Python `b""`, a non-nil empty Go slice, or a non-null C pointer with length zero. An explicitly empty payload rejects response construction after accepting an otherwise valid registration; its consumed registration marker remains durable, and retrying that registration is rejected. Use a fresh registration attempt after this failure. A null C pointer with a nonzero length is an invalid argument and is rejected before acceptance.

The WASM registration operation retains its legacy payload inference with argument zero and accepts argument one to mark a payload as supplied, including empty bytes. Other presence values are invalid. The Go WASM backend sets this flag from whether the input slice is nil.

## Peer retirement and limits

`PersistentServer::retire_peer`, `RowServer::retire_peer`, `CachedRowServer::retire_peer`, and `RowSession::retire_peer` retire an established peer. The C functions are `beaconcrypt_server_retire_peer`, `beaconcrypt_row_server_retire_peer`, and `beaconcrypt_row_session_retire_peer`; Go and Python expose `RetirePeer` and `retire_peer`. Each returns whether a live peer was retired. A snapshot owner commits the removal before returning, and the next snapshot simply omits the peer. A row owner rewrites the peer row as a tombstone: the same bound header and key at the next generation with an empty payload. Row owners treat a tombstone as an absent peer. Older library versions reject it as an invalid row. In a row session, retirement is the session's one native operation and commits atomically with the transaction's application rows. Retirement keeps the registration replay marker, and retired key IDs are never reassigned.

Snapshot owners report peer and marker counts (`peer_count` and `registration_marker_count`, Go `PeerCounts`, C `beaconcrypt_server_peer_counts`) and accept a runtime peer limit (`set_max_peers`, Go `SetMaxPeers`, C `beaconcrypt_server_set_max_peers`, where zero removes the limit). The limit is not saved in snapshots. At the limit, acceptance fails with `CapacityExceeded` (C `STATUS_CAPACITY`, Go `StatusCapacity`, Python code `capacity_exceeded`) before it consumes the replay marker, so the beacon can retry the same bundle later. Completion checks the limit again; a registration refused there has consumed its marker and the beacon must generate a new bundle. Neither refusal poisons the owner. Row owners have no built-in limit: keep a quota in an application row and check it in the `RegistrationTransaction` acceptance callback, in the same transaction as the marker.

Snapshot owners re-encode the complete state, every peer and every marker, on every commit. With many registrations, prefer the row API, whose per-operation cost does not depend on the number of peers.

## Snapshot API

`PersistentServer<S>` stores a complete server checkpoint through an application-supplied `SnapshotStore`. `load` returns the trusted current snapshot, or absence for an empty store. Compare-and-swap (CAS) atomically compares the complete expected `SnapshotHead` and durably saves the replacement; an absent expected head permits creation only in an empty store.

```rust
pub trait SnapshotStore {
    fn load(&self) -> Result<Option<ServerSnapshot>, PersistenceError>;

    fn compare_and_swap(
        &mut self,
        expected: Option<&SnapshotHead>,
        replacement: &ServerSnapshot,
    ) -> Result<bool, PersistenceError>;
}

let server = PersistentServer::create(server_kid, Some(&ed25519_seed), Some(&mldsa_seed), store.clone())?;

// Drop the live owner before restoring it from the store.
drop(server);
let mut server = PersistentServer::restore(store)?;
```

`Ok(None)` from `load` means absence; `Ok(false)` from CAS means a comparison or successor-validation conflict; `Ok(true)` means confirmed durable commit. Return `PersistenceError::Storage` for a failed read or a definite write failure, and `CommitUnknown` when a write may have committed. See the [Rust example](../beaconcrypt/examples/rust/main.rs) for a complete save-and-restart flow.

A state-changing operation commits the next generation before releasing its result, including sends that consume a key without producing ciphertext. Restoration commits an activation generation. Operations that leave protocol state unchanged create no generation. In particular, a rejected receive neither loads the store nor invokes CAS; detecting a stale owner can wait until its next state-changing operation, which must still win CAS before releasing output.

Snapshot failure handling distinguishes these cases:

| Outcome | State and recovery |
| --- | --- |
| Unchanged protocol rejection | No state change or persistence write |
| CAS conflict, failed write, or unknown commit | No operation output; the owner is poisoned and must be restored from authoritative storage |
| Failed snapshot export read | The error is returned; an otherwise healthy owner remains usable |
| `OutputEncoding` after an accepted receive | The key is already durably consumed; the owner remains usable, but constructing the returned update failed |

Tentative receive plaintext is held in wiping buffers until durable acceptance. Persistence does not guarantee delivery: a crash after commit and before returning a result can lose that result while retaining key consumption. Use application transactions with row storage when cryptographic state and a recoverable result must commit together.

### Snapshot bindings

Python storage objects implement `load() -> bytes | None` and `compare_and_swap(expected: SnapshotHead | None, replacement: bytes) -> bool`; storage failures raise exceptions.

```python
from beaconcrypt import BeaconCryptServer

server = BeaconCryptServer.create_with_store(server_kid, ed25519_seed, mldsa_seed, store)
response = server.register_beacon(registration, initial_message)
# The store has committed the registration before response is returned.

del server
server = BeaconCryptServer.restore(store)
# Restoration commits its activation generation before returning.
```

Go provides `SnapshotStore`, `NewServerWithStore`, `NewServerWithStoreAndLineage`, and `RestoreServer`. Store methods return errors as well as their load or CAS result. Python's optional `lineage` argument and Go's lineage constructor correspond to Rust's `create_with_lineage`.

C provides `beaconcrypt_server_create_with_store`, `beaconcrypt_server_create_with_store_and_lineage`, and `beaconcrypt_server_restore_with_store`. `beaconcrypt_SnapshotStoreCallbacks` contains an application context, load and CAS callbacks, and an optional destructor. Constructors consume the context: the destructor runs exactly once on construction failure or server destruction. Without a destructor, the application must keep the context alive for the server's lifetime.

The C load callback calls its borrowed sink exactly once with a nonempty snapshot and returns `true`, or omits the sink and returns `false` for absence. The sink copies bytes synchronously. CAS receives a borrowed expected head, or null for creation, and borrowed replacement bytes. It must complete its durable transaction before returning `true`. Copy any bytes retained beyond a callback. Callbacks must not retain sinks, unwind through the C ABI, or reenter their server. Serialize all calls on one C handle, including status inspection and destruction; a shared store must also synchronize its own transactions.

Use `beaconcrypt_SnapshotStoreCallbacksV2` and the constructors ending in `_v2` to distinguish storage failures from absence or conflict. Its optional `last_error(context)` callback reports `STATUS_OK`, `STATUS_STORAGE` (13), or `STATUS_COMMIT_UNKNOWN` (15) for the preceding load or CAS; reset the status at the beginning of each operation. The original callback layout retains its Boolean absence/conflict convention. Go uses V2 automatically and preserves the original error as `PersistenceError.Cause`; Python retains callback exceptions as `__cause__`. Foreign CAS errors and panics are conservatively treated as unknown commits.

Storage failures use Go `StatusStorage`, Python code `storage`, and C `STATUS_STORAGE`; uncertain commits use `StatusCommitUnknown`, `commit_unknown`, and `STATUS_COMMIT_UNKNOWN`. Go exposes typed persistence errors and Python raises `PersistenceError`. C operations retain a status readable through `beaconcrypt_server_last_status`; durable constructors return status through an output pointer. Status inspection does not clear it. Ordinary rejected receives return `None` in Python, nil output with `ErrCrypto` in Go, or empty output with `STATUS_REJECTED` in C. Invalid arguments have separate errors, such as Go `ErrEmptyData` or C `STATUS_INVALID_ARGUMENT`. While a snapshot owner is poisoned, its server key identifier reports the last committed value, and peer identity and ratchet-status queries return nothing, because its in-memory peers may include uncommitted state.

All bindings expose the current snapshot head and poisoned state. Python provides `snapshot_head` and `validate_snapshot_successor`, Go provides `ParseSnapshotHead` and `ValidateSnapshotSuccessor`, and C provides `beaconcrypt_snapshot_head` and `beaconcrypt_snapshot_validate_successor`. Head and validation helpers return their status directly. An export checks the authoritative head and reports a stale-generation error if it has changed.

### Manual checkpoints

The checkpoint-only binding APIs use an in-memory store. The application must durably save `export_state` after every state-changing call and before using its ciphertext, plaintext, registration token or response. Save after registration and encryption attempts even when they fail: key consumption or registration acceptance may already have changed state. A normal rejected receive leaves checkpoint bytes unchanged and needs no save. Transport-size rejection can also leave state unchanged, but a combined registration helper may already have committed acceptance before rejecting an oversized response.

```python
state = server.export_state()
with open("server-state.bin", "wb") as state_file:
    state_file.write(state)

del server
with open("server-state.bin", "rb") as state_file:
    server = BeaconCryptServer.from_state(state_file.read())

# Save the activation generation before using the restored server.
with open("server-state.bin", "wb") as state_file:
    state_file.write(server.export_state())
```

This example illustrates API usage; the application must supply durable, rollback-resistant file storage. Import trusts the supplied bytes as current. A standalone checkpoint cannot detect stale rollback or coordinate two independent restorations. Use store-backed constructors for crash-atomic persistence and concurrent owners.

Go uses `Server.ExportState` and `NewServerFromState`; C uses `beaconcrypt_server_export_state` and `beaconcrypt_server_new_from_state`. Runnable examples are available for [Python](../examples/python/main.py), [Go](../examples/go/main.go), and [C](../examples/c/main.c).

### Snapshot format

The export is a binary version-4 envelope containing a format identifier, lineage, generation, previous-snapshot digest, payload length and canonical JSON server state. The unkeyed digest identifies exact bytes and links generations. Store implementations should use `replacement.validate_successor(expected)` inside the CAS transaction to check the envelope, exact next generation, same lineage and complete parent digest. These checks supplement the storage requirements above.

The JSON payload has the following shape. Ellipses stand for omitted bytes; this is an illustration, not an importable checkpoint.

```text
{
    "identity_key": [1, 14, [/* 32-byte Ed25519 seed */ ...]],
    "mldsa_identity_seed": [/* independent 32-byte ML-DSA-65 seed */ ...],
    "identity_key_kid": 0,
    "server_kid": 1,
    "known_ids": {
        "1": {
            "pk": [1, /* 32-byte Ed25519 public key */ ...],
            "session_transcript_hash": [/* 64-byte digest */ ...],
            "ratchet": {
                "send_key": [6, 8, [/* 32-byte chain */ ...]],
                "recv_key": [6, 9, [/* 32-byte chain */ ...]],
                "send_ctr": 2,
                "recv_past": {},
                "recv_ctr": 1
            }
        }
    },
    "consumed_registrations": [[/* 64-byte registration identifier */ ...]]
}
```

`identity_key_kid` identifies the server, `server_kid` is the last allocated peer ID, and `known_ids` holds established peers. Each peer retains the exact session transcript hash used to reconstruct [session associated data](protocol.md#session-associated-data). Snapshot version 4 and row version 2 persist this digest independently of the ratchet. Restoration trusts its origin in storage; it does not replay the handshake.

Each ratchet has five fields: `send_key`, `recv_key`, `send_ctr`, `recv_past` and `recv_ctr`. Message send keys are never persisted. `consumed_registrations` is the permanent replay history, including accepted registrations whose response construction failed. Each sorted 64-byte entry concatenates the decoded Beacon identity public key and decoded one-time X25519 public key.

Restoration accepts only snapshot version 4. It rejects missing or extra fields, incorrect key/hash lengths or roles, duplicate or noncanonical map keys, invalid counters or cached sequences, and malformed or duplicate registration history. Peer IDs and cached sequences use numeric order. There must be at least as many replay-history entries as committed peers.

The receive cache holds up to 50 skipped keys. A full restored cache can still accept the next no-skip future record; a farther record requiring more skipped keys is rejected until an authentic cached receive frees capacity. Authentication failure leaves the restored state unchanged.

## Per-peer state observations

Raw `Server` methods through `ProviderServer` can return a message together with an inert view of the resulting peer ratchet:

```rust
fn encrypt_and_update(&mut self, bytes: &[u8], kid: u64) -> Option<SendState>;
fn decrypt_and_update(&mut self, bytes: &[u8]) -> Option<RecvState>;
fn encrypt_and_update_json(&mut self, bytes: &[u8], kid: u64) -> Option<String>;
fn decrypt_and_update_json(&mut self, bytes: &[u8]) -> Option<String>;
```

`PersistentServer` exposes the same operations with `Result<Option<T>, PersistenceError>` return values and commits before returning an update. `SendState` and `RecvState` contain `kid`, the consumed key's `seq`, an inert `RatchetSnapshot` in `state`, and the message bytes in `data`. The JSON wrappers encode those fields as an object:

```json
{
    "kid": 1,
    "seq": 2,
    "state": "{\"send_key\":[6,8,[...]],\"recv_key\":[6,9,[...]],\"send_ctr\":2,\"recv_past\":{},\"recv_ctr\":1}",
    "data": "AAAAABMAAAA="
}
```

`data` is the message payload as standard padded base64 (RFC 4648 with `=` padding), about 1.33 times the payload size. Go decodes it directly into a `[]byte` field, and Python with `base64.b64decode`. Earlier releases encoded it as an array of decimal byte values.

`RatchetSnapshot` is a serialization-only JSON string containing secret state. It cannot be converted to a live ratchet and is not a complete server checkpoint. Python exposes it through `EncryptState.state()` and Go through `EncryptState.State`. Use full persistence to resume sessions.
