from collections.abc import Sequence
from typing import Callable, Final, Literal, Protocol, final

MAX_MESSAGE_SIZE: Final[int]
"""Maximum complete encoded transport message in bytes; snapshots and JSON state are uncapped."""

class PersistenceError(ValueError):
    """Persistence failure; callback exceptions are preserved as __cause__."""

    code: Literal[
        "missing_snapshot",
        "invalid_snapshot",
        "non_canonical_snapshot",
        "stale_generation",
        "generation_exhausted",
        "encoding",
        "output_encoding",
        "initialization",
        "digest",
        "poisoned",
        "storage",
        "commit_unknown",
    ]

@final
class SnapshotHead:
    def __new__(
        cls, lineage: bytes, generation: int, digest: bytes
    ) -> SnapshotHead: ...
    @property
    def lineage(self) -> bytes: ...
    @property
    def generation(self) -> int: ...
    @property
    def digest(self) -> bytes: ...
    def __hash__(self) -> int: ...
    def __eq__(self, other: object) -> bool: ...

class _SnapshotStore(Protocol):
    """Trusted durable, linearizable, rollback-resistant storage; callbacks cannot reenter the same server."""

    def load(self) -> bytes | None: ...
    def compare_and_swap(
        self, expected: SnapshotHead | None, replacement: bytes
    ) -> bool: ...

def snapshot_head(data: Sequence[int]) -> SnapshotHead:
    """Parse an envelope head without authenticating its provenance."""

def validate_snapshot_successor(
    data: Sequence[int], expected: SnapshotHead | None = None
) -> SnapshotHead:
    """Validate envelope succession inside the store's atomic comparison transaction."""

@final
class BeaconCryptBeacon:
    def __new__(
        cls, /, server_kid: int, server_id_pk: bytes, server_mldsa_pk: bytes
    ) -> BeaconCryptBeacon:
        """Raise ValueError on a bad key length or reported initialization/key-generation failure."""

    def decrypt_server_message(self, /, data: Sequence[int]) -> bytes | None: ...
    def encrypt_message_to_server(self, /, data: Sequence[int]) -> bytes | None: ...
    def encrypt_message_to_server_outcome(
        self, /, data: Sequence[int]
    ) -> SendResult: ...
    def generate_registration(self, /) -> bytes | None:
        """
        Begin the beacon registration process. The output buffer should be sent as-is over the network.
        """

    def process_initial_message(self, /, data: Sequence[int]) -> bytes | None:
        """
        Process the registration response and optional initial data. The raw buffer sent by the server must be passed as-is as `data`.
        The response contains the contents of the initial message, or `0xFF` if there was none. Once this function returns a value, the beacon is registered.
        `None` for a response rejected before the Server signature verifies leaves the registration pending, so the genuine response can still be processed; a failure after the signature verifies aborts the beacon.
        """

@final
class BeaconCryptServer:
    """Protocol rejection returns None; persistence failures raise PersistenceError and failed commits poison the owner."""

    def __new__(
        cls, /, kid: int, id_seed: bytes | None, mldsa_seed: bytes | None
    ) -> BeaconCryptServer:
        """Create an in-memory checkpoint owner; persistence failures raise PersistenceError."""

    @staticmethod
    def create_with_store(
        kid: int,
        id_seed: bytes | None,
        mldsa_seed: bytes | None,
        store: _SnapshotStore,
        lineage: bytes | None = None,
    ) -> BeaconCryptServer:
        """Create and durably commit generation zero before returning; store callbacks cannot reenter this server."""

    @staticmethod
    def restore(store: _SnapshotStore) -> BeaconCryptServer:
        """Validate and activate the current trusted snapshot by compare-and-swap before returning."""

    def head(self) -> SnapshotHead: ...
    def is_poisoned(self) -> bool: ...
    def decrypt_and_update(self, /, data: Sequence[int]) -> EncryptState | None: ...
    def decrypt_and_update_json(self, /, data: Sequence[int]) -> str | None: ...
    def decrypt_beacon_message(self, /, data: Sequence[int]) -> bytes | None: ...
    def encrypt_and_update(
        self, /, data: Sequence[int], kid: int
    ) -> EncryptState | None: ...
    def encrypt_and_update_json(
        self, /, data: Sequence[int], kid: int
    ) -> str | None: ...
    def encrypt_to_beacon(self, /, data: Sequence[int], kid: int) -> bytes | None: ...
    def encrypt_to_beacon_outcome(
        self, /, data: Sequence[int], kid: int
    ) -> SendResult: ...
    def encrypt_and_update_outcome(
        self, /, data: Sequence[int], kid: int
    ) -> SendResult: ...
    def encrypt_and_update_json_outcome(
        self, /, data: Sequence[int], kid: int
    ) -> SendResult: ...
    def export_state(self, /) -> bytes:
        """
        Read this owner's committed plaintext checkpoint from its trusted store.

        With the default in-memory store, save after every potentially mutating call, including failures, and before using its output. Rejected receives leave the checkpoint unchanged. Persistence failures raise PersistenceError rather than returning None.
        """

    @staticmethod
    def from_state(state: Sequence[int]) -> BeaconCryptServer:
        """
        Restore trusted checkpoint bytes. The bytes do not authenticate themselves or prevent stale rollback. Restoration advances the generation, so export and save the returned server immediately before using it.
        """

    def id_pk(self, /) -> bytes: ...
    def mldsa_public_key(self, /) -> bytes: ...
    def retire_peer(self, /, kid: int) -> bool:
        """Retire an established peer and durably commit the removal. Its frames and sends are then refused; its replay marker is kept and its key ID is never reassigned. Returns whether a peer was removed."""

    def peer_count(self, /) -> int:
        """Return the number of established peers. Raises PersistenceError while poisoned."""

    def registration_marker_count(self, /) -> int:
        """Return the number of retained registration replay markers, which are never removed. Raises PersistenceError while poisoned."""

    def set_max_peers(self, /, max_peers: int | None) -> None:
        """Limit established peers, or remove the limit with None or 0. Registration at the limit raises PersistenceError with code "capacity_exceeded"; acceptance is refused before it consumes the replay marker. The limit is not saved in snapshots."""

    def register_beacon(
        self, /, reg_buffer: bytes, initial_message: bytes | None
    ) -> RegResponse | None: ...

@final
class EncryptState:
    def data(self, /) -> bytes: ...
    def key_id(self, /) -> int: ...
    def seq(self, /) -> int: ...
    def state(self, /) -> str:
        """
        Return inert plaintext ratchet JSON for observation only.

        It is secret-bearing, unauthenticated, and not restorable.
        """

@final
class SendResult:
    """Exact send effect; changed is true for sent and consumed_without_output. Only sent carries a value and metadata. Persistence failures raise instead of releasing a result."""

    @property
    def outcome(self) -> Literal["rejected", "sent", "consumed_without_output"]: ...
    @property
    def changed(self) -> bool: ...
    @property
    def value(self) -> bytes | EncryptState | str | None: ...
    @property
    def key_id(self) -> int | None: ...
    @property
    def seq(self) -> int | None: ...

@final
class RegResponse:
    def key_id(self, /) -> int: ...
    def serialized(self, /) -> bytes: ...

class RowPersistenceError(ValueError):
    """A database row failure; callback exceptions are retained as __cause__."""

    code: Literal[
        "storage",
        "conflict",
        "missing_identity",
        "invalid_row",
        "invalid_session",
        "generation_exhausted",
        "initialization",
        "encoding",
    ]

class _RowStore(Protocol):
    """Serializable durable database transactions; raise on failure. Load locks selected rows or provides equivalent isolation, including absent-key races. Commit must finish the outer transaction. Rollback must safely end a failed transaction. Callbacks cannot reenter their server."""

    def begin(self) -> None: ...
    def load(self, key: bytes) -> bytes | None: ...
    def store(self, key: bytes, value: bytes) -> None: ...
    def commit(self) -> None: ...
    def rollback(self) -> None: ...

@final
class RowMessage:
    """Message bytes with authenticated peer and consumed-sequence metadata; session callback results remain pending until the outer call succeeds."""

    @property
    def data(self) -> bytes: ...
    @property
    def key_id(self) -> int: ...
    @property
    def seq(self) -> int: ...

class RowRegistrationError(RowPersistenceError):
    """A failed registration phase; completion means acceptance definitely committed."""

    phase: Literal["acceptance", "completion"]

@final
class RowTransition:
    """Pending native effect inside a trusted transaction callback."""

    @property
    def message(self) -> RowMessage | None: ...
    @property
    def changed(self) -> bool: ...

@final
class RowRegistrationDecision:
    @staticmethod
    def return_result(data: bytes) -> RowRegistrationDecision: ...
    @staticmethod
    def continue_registration(data: bytes) -> RowRegistrationDecision: ...

@final
class RowSession:
    """Callback-scoped access to isolated application rows and zero or one native attempt. Do not publish pending outputs before the outer call succeeds, or reenter the owning server. Methods reject use after callback return."""

    def load(self, key: bytes) -> bytes | None: ...
    def store(self, key: bytes, value: bytes) -> None: ...
    def encrypt_to_beacon(self, data: bytes, kid: int) -> RowTransition: ...
    def decrypt_beacon_message(self, data: bytes) -> RowTransition: ...
    def accept_registration(self, data: bytes) -> bool: ...
    def retire_peer(self, kid: int) -> bool:
        """Retire an established peer as this session's native operation, composed with its application rows. Returns whether a peer was retired."""

    def complete_registration(
        self, initial_message: bytes | None = None
    ) -> RowTransition: ...

class BeaconCryptRowServer:
    """A database-backed server with independent peer records; no full-state checkpoint is loaded or written for messages."""

    @staticmethod
    def create(
        kid: int,
        id_seed: bytes | None,
        mldsa_seed: bytes | None,
        store: _RowStore,
        lineage_bytes: bytes,
    ) -> BeaconCryptRowServer: ...
    @staticmethod
    def open(store: _RowStore, lineage_bytes: bytes) -> BeaconCryptRowServer: ...
    def close(self) -> None: ...
    def cache_capacity(self) -> int: ...
    def cached_peer_count(self) -> int: ...
    def clear_cache(self) -> None: ...
    def lineage(self) -> bytes: ...
    def id_pk(self) -> bytes: ...
    def mldsa_public_key(self) -> bytes: ...
    def register_beacon(
        self,
        reg_buffer: bytes,
        initial_message: bytes | None = None,
    ) -> RegResponse | None: ...
    def encrypt_to_beacon(self, data: Sequence[int], kid: int) -> bytes | None: ...
    def encrypt_to_beacon_outcome(
        self, data: Sequence[int], kid: int
    ) -> SendResult: ...
    def decrypt_beacon_message(self, data: Sequence[int]) -> bytes | None: ...
    def encrypt_to_beacon_with_metadata(
        self, data: Sequence[int], kid: int
    ) -> RowMessage | None: ...
    def decrypt_beacon_message_with_metadata(
        self, data: Sequence[int]
    ) -> RowMessage | None: ...
    def retire_peer(self, kid: int) -> bool:
        """Retire an established peer in its own durable transaction: its row becomes a tombstone and later frames and sends are refused. The replay marker is kept and the key ID is never reassigned. Returns whether a peer was retired."""

    def transaction(self, callback: Callable[[RowSession], bytes]) -> bytes: ...
    def registration_transaction(
        self,
        accept: Callable[[RowSession], RowRegistrationDecision],
        complete: Callable[[RowSession, bytes], bytes],
    ) -> bytes: ...

class _CachedRowStore(_RowStore, Protocol):
    """Optional exact-value expectation support. Protect expected bytes or absence through commit; return False for conflict, None or True for staged/satisfied, and raise for storage failure."""

    def expect(self, key: bytes, expected: bytes | None) -> bool | None: ...

@final
class BeaconCryptCachedRowServer(BeaconCryptRowServer):
    """Bounded decoded-peer caching with authoritative database validation. Missing store.expect falls back to load and compare. Capacity zero disables caching."""

    @staticmethod
    def create(
        kid: int,
        id_seed: bytes | None,
        mldsa_seed: bytes | None,
        store: _RowStore,
        lineage_bytes: bytes,
        cache_capacity: int,
    ) -> BeaconCryptCachedRowServer: ...
    @staticmethod
    def open(
        store: _RowStore, lineage_bytes: bytes, cache_capacity: int
    ) -> BeaconCryptCachedRowServer: ...
