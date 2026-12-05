-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordInitializedAlias
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaque
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicRecordOpaqueInitialized
import BeaconcryptCore.Computational.RegistrationNativeG3NativeRepeatUniformBound
import BeaconcryptCore.Computational.RegistrationNativeG3NativeStartupFields
import BeaconcryptCore.Computational.RegistrationNativeG3NativeUniformAuditBound
/-! The native audit term from the actual nonce comparison is the original initialized guarded audit. Original supported startup supplies the seed-cache fact internally, retaining all source failures and the reached World. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordServiceCaps (Kind Counted)
open RegistrationNativeSuffixKeyPrf (Secret)
open RegistrationNativePlatformPublicRecordOpaqueInitialized (Context prior)
variable {I KemSK Platform E Value : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) (selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)

/-- The genuine original uninstrumented native guarded audit after exact original startup, KEM and candidate draws. -/
noncomputable def audit (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ProbComp Bool := do
  let context ← prior setup source ensureInit identityIndex serverKeyId budget
  let profile ← RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected
  let candidate ← $ᵗ Secret
  match context.2.2.2.1 with
  | none => pure false
  | some started => do
      let cells ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.auditRun
        setup checks wire route source context.1 context.2.1 candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val profile.pairs profile.publicKey profile.challenge candidate)
        selected.val selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        budget cells started previous none context.2.2.2.2
        (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1,started.credential.publicKey,serverKeyId⟩))

/-- The same native audit is exactly the original startup-inclusive guarded audit; source order, failures and reached World/cache are unchanged. -/
theorem audit_source (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) :
    audit setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous =
    RegistrationNativePlatformG3UniformAudit.audit setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  unfold audit RegistrationNativePlatformG3UniformAudit.audit
  refine bind_congr_of_forall_mem_support _ fun context supported => ?_
  refine bind_congr fun profile => ?_
  refine bind_congr fun candidate => ?_
  cases success : context.2.2.2.1 with
  | none => rfl
  | some started =>
      obtain ⟨_sessions,_beacons,_parsed,_unused,seedEmpty⟩ := RegistrationNativePlatformPublicRecordOpaqueInitialized.prior_fields
        setup source ensureInit identityIndex serverKeyId budget context started supported success
      refine bind_congr fun cells => ?_
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.auditRun
      have overlay (drawn : RegistrationNativeG3AuditedWorld.Seeds (budget.cap 4 + budget.cap 5)) :
          RegistrationNativeG3GuardedCoupling.overlay context.2.2.2.2 drawn = drawn := by
        funext slot
        simp [RegistrationNativeG3GuardedCoupling.overlay,seedEmpty,PqxdhRecordLiftLazyTable.initial,OracleComp.completeTable]
      simp only [overlay]
      refine bind_congr fun drawn => ?_
      unfold RegistrationNativePlatformG3RepeatRun.original RegistrationNativePlatformMaterializedWhole.world
      simp only [RegistrationNativePlatformPublicFrontend.run,← QueryImpl.simulateQ_compose,
        RegistrationNativePlatformG3RepeatRun.backend,
        RegistrationNativePlatformG3UniformOpaqueNative.privateState,RegistrationNativeSelectiveHiddenInterpreter.initial]
      rfl
/-- The exact original audit term pays the same one startup-inclusive recovery loss, with no additional cryptographic charge. -/
theorem audit_bound (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let flag ← (audit setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] ≤
      RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  simpa only [← audit_source setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous,
    RegistrationNativePlatformG3UniformOpaque.recoveryLoss] using
    RegistrationNativePlatformG3UniformAudit.bound setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit_bound
