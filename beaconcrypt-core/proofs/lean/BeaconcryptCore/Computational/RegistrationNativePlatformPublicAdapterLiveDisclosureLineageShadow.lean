-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInterface
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
import BeaconcryptCore.Computational.RawCtxChainInitialization
/-! The actual private source-stage tape determines persistent registration-root origins at installed record handles. Each callback opening clears its local pending birth; only that callback's successful current-source first-record stage can assign a root at its successful Build/Finish closing. Every later ordinary send/raw receive preserves those immutable origins. Derivation handles below retain the root, initial role split and actual logical position. The source-to-handle kernel invariant and cryptographic freshness closure remain separate obligations; this module does not infer either from these bookkeeping laws. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
open RawCtxSourceChainHandles (Chain)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

inductive Birth where
  | server (initial : registration.ServerInitialKdf) (completed : registration.ServerResponseHash)
  | beacon (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)

def Birth.root : Birth → RatchetChain
  | .server initial _ => ⟨initial.pending.request.input⟩
  | .beacon initial _ => initial.agreement.root

def Birth.kernel : Birth → ConcreteRatchetKernel
  | .server _ completed => completed.kernel
  | .beacon _ completed => completed.kernel

def stageBirth : Stage → Option Birth
  | .firstRecord initial (.ok (.Ok completed)) => some (.server initial completed)
  | .beaconFirstRecord initial (.ok (.Ok completed)) => some (.beacon initial completed)
  | _ => none

structure Origin where
  callback : Nat
  birth : Birth

structure State where
  position : Nat
  pending : Option Origin
  roots : RecordOwner → Option Origin

def empty : State := ⟨0, none, fun _ => none⟩

def stage (selected : Stage) (before : State) : State :=
  match stageBirth selected with
  | none => before
  | some birth => { before with pending := some ⟨before.position, birth⟩ }

noncomputable def close (query : Spec.Domain) (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) : State :=
  let next := match query, reply, before.pending with
    | .inl (.inr (.build _ _)), .ok (some response, _), some origin =>
        match origin.birth with
        | .server _ _ => { before with roots := Function.update before.roots (.serverPeer response.keyId) (some origin) }
        | _ => before
    | .inl (.inr (.finish owner _)), .ok (some _, _), some origin =>
        match origin.birth with
        | .beacon _ _ => { before with roots := Function.update before.roots (.beacon owner) (some origin) }
        | _ => before
    | _, _, _ => before
  { next with pending := none }

noncomputable def step (event : Event n KemSK R P) (before : State) : State :=
  match event with
  | .opened _ _ => { before with position := before.position + 1, pending := none }
  | .stage selected => stage selected before
  | .closed query reply _ => close query reply before

noncomputable def scan (log : Log n KemSK R P) (before : State := empty) : State := log.foldl (fun current event => step event current) before

omit material platform ed in
/-- The Server source initializer contributes its exact reached 32-byte root request, never a reconstructed inverse key. -/
theorem server_root (initial : registration.ServerInitialKdf) (completed : registration.ServerResponseHash) :
    (Birth.server initial completed).root.bytes = initial.pending.request.input := rfl

omit material platform ed in
/-- The Beacon stage carries the same reached agreement capability and its actual root. -/
theorem beacon_root (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon) :
    (Birth.beacon initial completed).root = initial.agreement.root := rfl

/-- Reached source-stage roots are private history, including when a later callback aborts. -/
theorem scan_append (first second : Log n KemSK R P) (before : State) :
    scan (first ++ second) before = scan second (scan first before) := by
  exact List.foldl_append

/-- A new literal source callback cannot reuse any previous callback's uninstalled first-record stage. -/
theorem opened (query : Spec.Domain) (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P)
    (before : State) :
    step (.opened query stored) before = { before with position := before.position + 1, pending := none } := rfl

/-- A successful Build closing installs only that callback's actual source first-record root at its actual returned assigned peer handle. -/
theorem server_close (session : Nat) (payload : Option (Slice U8)) (response : PqxdhServerRegistrationPublication.Response)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (before : State) (origin : Origin) (initial : registration.ServerInitialKdf) (completed : registration.ServerResponseHash)
    (pending : before.pending = some origin) (actual : origin.birth = .server initial completed) :
    (close (.inl (.inr (.build session payload))) (.ok (some response, objects)) before).roots (.serverPeer response.keyId) = some origin := by
  simp [close, pending, actual]

/-- A successful Finish closing uses that callback's actual reached Beacon root and its actual addressed owner. -/
theorem beacon_close (owner : Nat) (packet : Slice U8) (application : Pqxdh.Bytes)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (before : State) (origin : Origin) (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
    (pending : before.pending = some origin) (actual : origin.birth = .beacon initial completed) :
    (close (.inl (.inr (.finish owner packet))) (.ok (some application, objects)) before).roots (.beacon owner) = some origin := by
  simp [close, pending, actual]

/-- Every Server send preserves all prior root origins, including a failed optional sealing/write result. -/
theorem server_send (identifier : U64) (plaintext : Slice U8)
    (reply : RustM (Spec.Range (.inl (.inr (.serverSend identifier plaintext))) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) :
    (close (.inl (.inr (.serverSend identifier plaintext))) reply before).roots = before.roots := by
  cases reply <;> simp [close]

/-- Server raw routing cannot rewrite a registered root origin, on opening success, rejection, failure or divergence. -/
theorem server_raw (packet : Slice U8)
    (reply : RustM (Spec.Range (.inl (.inr (.serverRaw packet))) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) :
    (close (.inl (.inr (.serverRaw packet))) reply before).roots = before.roots := by
  cases reply <;> simp [close]

/-- Every Beacon send retains the original registration root independently of its returned ciphertext. -/
theorem beacon_send (owner : Nat) (plaintext : Slice U8)
    (reply : RustM (Spec.Range (.inl (.inr (.beaconSend owner plaintext))) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) :
    (close (.inl (.inr (.beaconSend owner plaintext))) reply before).roots = before.roots := by
  cases reply <;> simp [close]

/-- Raw receives retain the registration origin while their complete current source kernel controls skipped and future handles. -/
theorem beacon_raw (owner : Nat) (packet : Slice U8)
    (reply : RustM (Spec.Range (.inl (.inr (.beaconRaw owner packet))) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) :
    (close (.inl (.inr (.beaconRaw owner packet))) reply before).roots = before.roots := by
  cases reply <;> simp [close]

omit material platform ed in
def sendInput (beacon : Bool) (origin : Origin) (position : Nat) : Chain RatchetChain :=
  RawCtxSourceLineagePositions.inputAt (RawCtxChainInitialization.initialSend beacon (.root origin.birth.root)) position
omit material platform ed in
def receiveInput (beacon : Bool) (origin : Origin) (position : Nat) : Chain RatchetChain :=
  RawCtxSourceLineagePositions.inputAt (RawCtxChainInitialization.initialReceive beacon (.root origin.birth.root)) position

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.opened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.opened

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.server_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.beacon_raw
