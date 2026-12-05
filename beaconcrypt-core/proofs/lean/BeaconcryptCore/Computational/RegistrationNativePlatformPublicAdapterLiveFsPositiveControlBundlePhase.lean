-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildResponsePrefix
import BeaconcryptCore.Computational.RegistrationNativeOwnerFields
import BeaconcryptCore.Computational.RegistrationNativeScalarSource
/-! A successful literal Bundle stores its actual outgoing pending value and one-time scalar at the same selected owner. The receipt retains original callbacks, signing history and all reached environment effects before that phase update. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativeBeaconFrontend
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Auxiliary I : Type} {base : OracleSpec I}

private noncomputable def bundleTerminal (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM (RegistrationBeaconInitExecutor.Result Pqxdh.Bytes)) :
    M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) :=
  match reply with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok published) => do
    updatePhase index (.initSent published.pending oneTime)
    let _ ← effect (.inr (.advanceOwner owner.worldOwner .initSent))
    pure (.ok (some published.encoded))

/-- The real terminal callback keeps its effects and stores exactly the same published pending and scalar at its already-present owner. -/
theorem bundle_terminal_phase (index : Nat) (owner current : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : registration.PublishedBeaconInit Pqxdh.Bytes)
    (owners : State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (found : owners[index]? = some current)
    (result : (RustM (Option Pqxdh.Bytes) × State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (supported : result ∈ support (((bundleTerminal (n := n) (KemSK := KemSK) index owner oneTime (.ok (.Ok published))).run owners).run env)) :
    result.1.1 = .ok (some published.encoded) ∧
      result.1.2 = owners.set index { current with phase := .initSent published.pending oneTime } := by
  simp only [bundleTerminal, updatePhase, StateT.run_bind, StateT.run_modify, pure_bind, found,
    effect, StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  rcases supported with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
  exact ⟨rfl, rfl⟩

private noncomputable def bundleWithScalar (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) : M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) := do
  let published ← simulateQ (outgoing setup source index owner)
    (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
  bundleTerminal index owner oneTime published

/-- A successful literal outgoing path records its same publication and pending at the actual reached current owner. -/
theorem bundle_scalar_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (found : owners[index]? = some owner) (bytes : Pqxdh.Bytes)
    (after : (State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (supported : ((.ok (some bytes), after.1), after.2) ∈ support
      (((bundleWithScalar (n := n) setup wire index owner oneTime).run owners).run env)) :
    ∃ (published : registration.PublishedBeaconInit Pqxdh.Bytes)
      (current : Owner source) (outgoingOwners : State source)
      (outgoingEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary),
      ((.ok (.Ok published), outgoingOwners), outgoingEnv) ∈ support
        (((simulateQ (outgoing (n := n) setup source index owner)
          (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (inputs setup owner)
            ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)).run owners).run env) ∧
      published.encoded = bytes ∧ outgoingOwners[index]? = some current ∧
      RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner ∧
      after.1 = outgoingOwners.set index { current with phase := .initSent published.pending oneTime } := by
  simp only [bundleWithScalar, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, continued⟩ := supported
  cases reply : actual.1.1 with
  | fail error => simp [bundleTerminal, reply, StateT.run_pure] at continued
  | div => simp [bundleTerminal, reply, StateT.run_pure] at continued
  | ok result => cases result with
    | Err previous => simp [bundleTerminal, reply, StateT.run_pure] at continued
    | Ok published =>
      have metadata := RegistrationNativeOwnerFields.outgoing_metadata setup source index owner _ owners env actual called
      have selected := congrArg (fun roster => roster[index]?) metadata
      simp only [List.getElem?_map, found, Option.map_some] at selected
      obtain ⟨current, currentFound, currentMetadata⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨returned, stored⟩ := bundle_terminal_phase index owner current oneTime published actual.1.2 actual.2 currentFound
        ((.ok (some bytes), after.1), after.2) (by simpa only [reply] using continued)
      refine ⟨published, current, actual.1.2, actual.2, ?_,
        (Option.some.inj (RustM.ok.inj returned)).symm, currentFound, currentMetadata, stored⟩
      have same : ((.ok (.Ok published), actual.1.2), actual.2) = actual :=
        Prod.ext (Prod.ext reply.symm rfl) rfl
      rw [same]
      exact called

private theorem bundle_scalar_owners (owners : State source)
    (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (result : (PqxdhJointGapDh.ScalarBytes × State source) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (supported : result ∈ support
      (((sample (n := n) (KemSK := KemSK) PqxdhJointGapDh.sampleScalar).run owners).run env)) :
    result.1.2 = owners := by
  rw [RegistrationNativeScalarSource.sample_effects] at supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  exact (congrArg (fun value => value.1.2) same).symm

/-- Every successful original free Bundle stores its same outgoing pending value and actual sampled one-time scalar at the selected owner. -/
theorem bundle_free_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owners : State source) (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (bytes : Pqxdh.Bytes) (afterOwners : State source)
    (afterEnv : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (supported : ((.ok (some bytes), afterOwners), afterEnv) ∈ support
      (((bundle (n := n) setup source wire index).run owners).run env)) :
    ∃ (owner current : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
      (published : registration.PublishedBeaconInit Pqxdh.Bytes)
      (duringOwners outgoingOwners : State source)
      (duringEnv outgoingEnv : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State),
      owners[index]? = some owner ∧ duringOwners = owners ∧
      ((.ok (.Ok published), outgoingOwners), outgoingEnv) ∈ support
        (((simulateQ (outgoing (n := n) setup source index owner)
          (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (inputs setup owner)
            ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)).run duringOwners).run duringEnv) ∧
      published.encoded = bytes ∧ outgoingOwners[index]? = some current ∧
      RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner ∧
      afterOwners = outgoingOwners.set index { current with phase := .initSent published.pending oneTime } := by
  simp only [bundle, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none => simp only [found, StateT.run_pure, mem_support_pure_iff] at supported; cases supported
  | some owner =>
    simp only [found] at supported
    cases phase : owner.phase with
    | fresh =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨sampled, sampledSupport, continued⟩ := supported
      have sameOwners := bundle_scalar_owners owners env sampled sampledSupport
      have continued' : ((.ok (some bytes), afterOwners), afterEnv) ∈ support
          (((bundleWithScalar (n := n) setup wire index owner sampled.1.1).run sampled.1.2).run sampled.2) := by
        simp only [bundleWithScalar, StateT.run_bind, mem_support_bind_iff]
        obtain ⟨actual, called, rest⟩ := continued
        refine ⟨actual, called, ?_⟩
        cases reply : actual.1.1 with
        | fail error => simpa only [bundleTerminal, reply] using rest
        | div => simpa only [bundleTerminal, reply] using rest
        | ok result => cases result <;> simpa only [bundleTerminal, reply] using rest
      obtain ⟨published, current, outgoingOwners, outgoingEnv, called, encoded, currentFound, metadata, stored⟩ :=
        bundle_scalar_phase setup wire index owner sampled.1.1 sampled.1.2 sampled.2
          (sameOwners ▸ found) bytes (afterOwners, afterEnv) continued'
      exact ⟨owner, current, sampled.1.1, published, sampled.1.2, outgoingOwners, sampled.2, outgoingEnv,
        rfl, sameOwners, called, encoded, currentFound, metadata, stored⟩
    | freshWithCoins oneTime =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      have supported' : ((.ok (some bytes), afterOwners), afterEnv) ∈ support
          (((bundleWithScalar (n := n) setup wire index owner oneTime).run owners).run env) := by
        simp only [bundleWithScalar, StateT.run_bind, mem_support_bind_iff]
        obtain ⟨actual, called, rest⟩ := supported
        refine ⟨actual, called, ?_⟩
        cases reply : actual.1.1 with
        | fail error => simpa only [bundleTerminal, reply] using rest
        | div => simpa only [bundleTerminal, reply] using rest
        | ok result => cases result <;> simpa only [bundleTerminal, reply] using rest
      obtain ⟨published, current, outgoingOwners, outgoingEnv, called, encoded, currentFound, metadata, stored⟩ :=
        bundle_scalar_phase setup wire index owner oneTime owners env found bytes (afterOwners, afterEnv) supported'
      exact ⟨owner, current, oneTime, published, owners, outgoingOwners, env, outgoingEnv,
        rfl, rfl, called, encoded, currentFound, metadata, stored⟩
    | initSent pending oneTime | established completed | aborted control =>
      simp only [phase, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported

section Handle
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
variable (tag : PqxdhSecretInputKdf.RootOutput) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac))
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Unit))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "TS" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac
local notation "actualWriter" => RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit) (fun _ => pure (core.result.Result.Ok ()))

/-- Actual H Bundle success stores the same original pending and one-time scalar at the selected current owner, retaining its immutable metadata. -/
theorem bundle_h_phase (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) (index : Nat)
    (before after : StateH n controlSource Unit Unit) (bytes : alloc.vec.Vec U8)
    (supported : (.ok (some bytes), after) ∈ support
      (simulateQ (CellService.impl (TS).source world stop + CellService.coins)
        ((bundleH TS checks representation created selected pairs publicKey challenge actualWriter index).run before))) :
    ∃ (owner current : Owner controlSource) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      before.1.1.beacons[index]? = some owner ∧ after.1.1.beacons[index]? = some current ∧
      current.phase = .initSent pending oneTime ∧
      RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner := by
  obtain ⟨ownersAfter, envAfter, reached, rejoined, original⟩ := bundle_free_supported
    tag hmac checks representation created selected pairs publicKey challenge world stop index before (.ok (some bytes), after) supported
  have original' : ((.ok (some (TranscriptAuthParts.absSlice bytes)), ownersAfter), envAfter) ∈ support
      (((bundle (n := n) (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac)
        controlSource RegistrationNativeConcreteCodec.wire index).run (maskNativeH before.1.1).beacons).run
          (envPartH (maskNativeH before.1.1).server.world)) := by
    simpa only [RegistrationNativePlatformBundleEncodingMap.optional, Option.map_some] using original
  obtain ⟨owner, current, oneTime, published, _duringOwners, outgoingOwners, _duringEnv, _outgoingEnv,
      found, _sameOwners, _called, _encoded, currentFound, metadata, stored⟩ :=
    bundle_free_phase (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac)
      RegistrationNativeConcreteCodec.wire index (maskNativeH before.1.1).beacons
      (envPartH (maskNativeH before.1.1).server.world) (TranscriptAuthParts.absSlice bytes)
      ownersAfter envAfter original'
  refine ⟨owner, { current with phase := .initSent published.pending oneTime }, published.pending, oneTime,
    found, ?_, rfl, ?_⟩
  · change after = _ at rejoined
    rw [rejoined]
    change ownersAfter[index]? = some _
    rw [stored]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp currentFound).1
  · exact metadata

end Handle

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_terminal_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_terminal_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_scalar_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_scalar_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_free_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_free_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_h_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_h_phase
