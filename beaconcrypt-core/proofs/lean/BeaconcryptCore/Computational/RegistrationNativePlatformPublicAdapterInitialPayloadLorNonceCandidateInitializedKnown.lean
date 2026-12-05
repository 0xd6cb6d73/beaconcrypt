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
/-! The actual known-side repeated Server-demand event is averaged over the original effectful startup and actual KEM/candidate draws. The same initialized symbolic Word client supplies the recovery receipt without any new source, event or probability premise. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown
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

/-- The actual known-side repeated Server-demand test after successful original startup, at one actual profile and uniform candidate. -/
noncomputable def knownAfter (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (context : Context source (budget.cap 4 + budget.cap 5))
    (profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK) (candidate : Secret) : ProbComp Bool := by
  classical
  exact match context.2.2.2.1 with
  | none => pure false
  | some started => do
      let cells ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      let result ← RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun
        setup checks wire route source context.1 context.2.1 candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val profile.pairs profile.publicKey profile.challenge candidate)
        selected.val selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        budget cells started previous none context.2.2.2.2
        (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1,started.credential.publicKey,serverKeyId⟩))
      pure (decide (DemandRepeated (RegistrationNativeRelatedFamily.input setup.joint setup.dh context.1 context.2.1)
        (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh context.1 (setup.dh.publicKey context.2.1))) candidate
        (serverLog result.1.2.2)))

/-- The actual known-side demand event includes the exact original effectful startup, reserved KEM profile, uniform candidate and material table draws. -/
noncomputable def known (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ProbComp Bool := do
  let context ← prior setup source ensureInit identityIndex serverKeyId budget
  let profile ← RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected
  let candidate ← $ᵗ Secret
  knownAfter setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds mode adversary budget selected previous context profile candidate

/-- Actual initialized known-side repetition is bounded by the same full Word experiment's repeated-demand event; startup and candidate-prefix source facts are derived internally. -/
theorem known_le_repeat (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let flag ← (known setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] ≤
    Pr{let pair ← (RegistrationNativeSecretWordRecoveryBound.bytesView setup.source
      (fun candidate result => (candidate,result.1))
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual setup checks wire route source ensureInit identityIndex serverKeyId
        selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous))}[
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.Repeated setup source pair.1 pair.2] := by
  have prefixSource := RegistrationNativeSecretWordAliasPrior.bytesView_source setup.source
    (prior setup source ensureInit identityIndex serverKeyId budget)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.after setup checks wire route source serverKeyId selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)
    (fun candidate result => (candidate,result.1))
  unfold known RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual
  rw [prefixSource.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun context supported => ?_
  cases success : context.2.2.2.1 with
  | none =>
      simp only [knownAfter,success,prEvent_bind_eq_tsum,prEvent_pure,Bool.false_eq_true,ite_false,mul_zero,tsum_zero]
      exact bot_le
  | some started =>
      obtain ⟨sessions,_beacons,_parsed,_unused,seeds⟩ := RegistrationNativePlatformPublicRecordOpaqueInitialized.prior_fields
        setup source ensureInit identityIndex serverKeyId budget context started supported success
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.after,success]
      rw [(RegistrationNativeSecretWordAliasPrior.bytesView_source setup.source
        (RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected) _ _).prEvent_eq]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun profile => ?_
      unfold RegistrationNativeSecretWordRecoveryBound.bytesView
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun candidate => ?_
      have point := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup.repeated_le_word
        (setup := setup) (checks := checks) (wire := wire) (route := route) (source := source)
        (seed := context.1) (scalar := context.2.1) (candidate := candidate)
        (selectedOwner := selected.val) (selectedAccept := selectedAccept)
        (view := view) (failure := failure) (allocation := allocation) (reserveRegistration := reserveRegistration)
        (reservePeer := reservePeer) (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer)
        (budget := budget) (started := started) (previous := previous) (reached := context.2.2.2.2)
        (pairs := profile.pairs) (publicKey := profile.publicKey) (challenge := profile.challenge)
        serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1,started.credential.publicKey,serverKeyId⟩)
        (bounded _) seeds sessions
      simpa only [knownAfter,success,StateT.run'_eq,simulateQ_map,StateT.run_map,
        Functor.map_map,bind_pure_comp,prEvent_bind_eq_tsum,prEvent_map,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.Repeated,
        Prod.map_def,id_eq,decide_eq_true_eq] using point
/-- One original startup-inclusive recovery loss bounds the actual initialized known-side Server-repeat event, with all prefix sampling performed inside the concrete recovery adversary. -/
theorem known_bound (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let flag ← (known setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] ≤
      RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  exact (known_le_repeat setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous).trans
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.repeat_bound setup checks wire route source ensureInit identityIndex serverKeyId
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.knownAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.knownAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known_le_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known_le_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known_bound
