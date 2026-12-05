-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard
/-! The ongoing cache-free World executes actual stored-AD record routes with opaque selected material. Every owner shares the same retained derivation and component interpreter. Private produced-frame history records writer attempts, including failed formatting or reservation; selected nonce stopping is represented separately from the original optional source reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
open PqxdhRecordLiftInterface
abbrev Base (P : Type) := StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)
abbrev M (n : Nat) (P A : Type) := StateT (State n) (OptionT (Base P)) A
variable {n : Nat} {P E A : Type}

def produce (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : State n) : State n :=
  { before with produced := before.produced ++ frames.map fun frame => (tag, frame) }

noncomputable def serverStep (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) : M n P (RawCtxServerMixed.SourceSpec.Range query) := fun before =>
  match before.server with
  | none => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, before)
  | some server => OptionT.mk do
      let result ← (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve
          prior parent target nonce next) PqxdhRefinement.absBytes (fun _ => server.sender) route read query).run
            server.records).run).run []
      pure (result.1.map fun actual => (actual.1, produce (PqxdhDeploymentNative.serverTag query) result.2
        { before with server := some { server with records := actual.2 } }))

noncomputable def phaseStep (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    StateT (Phase × Nat) (OptionT (StateT Frames (Base P))) (RawCtxMixedOwner.SourceSpec.Range query) := fun before =>
  match before.1 with
  | .inactive _ => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, (before.1, before.2 + 1))
  | .established shell current => do
      let result ← (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve
        prior parent target nonce next shell.identityKeyId read query).run
          ⟨current, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩
      pure (result.1, (.established shell result.2.kernel, result.2.rawAttempts))

noncomputable def beaconStep (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    M n P (RawCtxMixedOwner.SourceSpec.Range query) := fun before =>
  match before.owners[owner]? with
  | none => pure (PqxdhDeploymentNative.absent query, before)
  | some phase => OptionT.mk do
      let result ← (((phaseStep source reserve prior parent target nonce next read query).run
        (phase, before.ownerRaw owner)).run).run []
      pure (result.1.map fun actual => (actual.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2
        { before with owners := before.owners.set owner actual.2.1, ownerRaw := Function.update before.ownerRaw owner actual.2.2 }))

noncomputable def privateWork
    (work : StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) A) : M n P A := fun before =>
  OptionT.lift (StateT.lift (work.run before))

noncomputable def handler (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (WorldSpec n) (M n P)
  | .inl created => fun before => OptionT.lift
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.initializeWorld created).run before)
  | .inr (.inl query) => privateWork
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.effects query)
  | .inr (.inr (.inl (.inl input))) => serverStep source reserve prior parent target nonce next route read (.inl input)
  | .inr (.inr (.inl (.inr raw))) => serverStep source reserve prior parent target nonce next route read (.inr raw)
  | .inr (.inr (.inr (owner, .inl plaintext))) => beaconStep source reserve prior parent target nonce next read owner (.inl plaintext)
  | .inr (.inr (.inr (owner, .inr raw))) => beaconStep source reserve prior parent target nonce next read owner (.inr raw)

noncomputable def guarded (implementation : QueryImpl (WorldSpec n) (M n P)) :
    QueryImpl (WorldSpec n) (M n P) := fun query before =>
  match CborRecordWorldClient.refusal query
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell before) with
  | some reply => pure (reply, before)
  | none => (implementation query).run before

/-- Frame publication changes only the same private produced list, with the original handle tag and all attempted frames retained in chronological order. -/
theorem produce_fields (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : State n) :
    (produce tag frames before).produced = before.produced ++ frames.map (fun frame => (tag, frame)) ∧
    (produce tag frames before).server = before.server ∧
    (produce tag frames before).owners = before.owners ∧
    (produce tag frames before).seeds = before.seeds := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The actual CBOR gate's refusal returns its literal source reply before every selected callback and preserves the complete opaque World and platform state. -/
theorem guarded_refused (implementation : QueryImpl (WorldSpec n) (M n P))
    (query : (WorldSpec n).Domain) (before : State n) (reply : (WorldSpec n).Range query)
    (refused : CborRecordWorldClient.refusal query
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell before) = some reply) :
    (guarded implementation query).run before = pure (reply, before) := by
  simp only [guarded, StateT.run, refused]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.produce_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.produce_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded_refused
