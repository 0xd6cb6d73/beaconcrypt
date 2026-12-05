-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordInitializedAlias
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaque
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicRecordOpaqueInitialized
import BeaconcryptCore.Computational.RegistrationNativeG3NativeRepeatUniformBound
import BeaconcryptCore.Computational.RegistrationNativeG3NativeStartupFields
import BeaconcryptCore.Computational.RegistrationNativeG3NativeUniformAuditBound
/-! The actual initialized hidden native Server-repeat event is compared to the exact known-side event and original audit, then charged to the same concrete startup-inclusive recovery adversary. All source and event comparisons are derived internally. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden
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

/-- Actual hidden-side native Server-demand test after the original startup and one actual KEM/candidate prefix. -/
noncomputable def hiddenAfter (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (context : Context source (budget.cap 4 + budget.cap 5))
    (profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK) (candidate : Secret) : ProbComp Bool := by
  classical
  exact match context.2.2.2.1 with
  | none => pure false
  | some started => do
      let cells ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      let result ← RegistrationNativeG3GuardedCoupling.hidden setup
        (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          (RegistrationNativeMldsa.owned source started.credential) context.1 context.2.1 candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val profile.pairs profile.publicKey profile.challenge candidate))
          ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks
            setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source started.credential)
            selected.val selectedAccept (setup.dh.publicKey context.2.1) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
            (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
              serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1,started.credential.publicKey,serverKeyId⟩))).run ((started.frontend,previous),[]))).run
                (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) none budget cells)) context.2.2.2.2
      pure (decide (DemandRepeated (RegistrationNativeRelatedFamily.input setup.joint setup.dh context.1 context.2.1)
        (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh context.1 (setup.dh.publicKey context.2.1))) candidate
        (serverLog result.1.2.2)))

/-- The initialized actual hidden-side repeated-demand game retains the original startup, KEM, candidate and material-table sampling. -/
noncomputable def hidden (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ProbComp Bool := do
  let context ← prior setup source ensureInit identityIndex serverKeyId budget
  let profile ← RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected
  let candidate ← $ᵗ Secret
  hiddenAfter setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds mode adversary budget selected previous context profile candidate

omit primitive in
private theorem bind_add {X : Type} (priorDraw : ProbComp X) (left right audit : X → ProbComp Bool)
    (step : ∀ x, Pr{let result ← left x}[result = true] ≤
      Pr{let result ← right x}[result = true] + Pr{let result ← audit x}[result = true]) :
    Pr{let result ← (priorDraw >>= left)}[result = true] ≤
      Pr{let result ← (priorDraw >>= right)}[result = true] + Pr{let result ← (priorDraw >>= audit)}[result = true] := by
  simp only [prEvent_bind_eq_tsum]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  simpa only [mul_add] using mul_le_mul' le_rfl (step x)
/-- Actual initialized hidden-side Server repetition costs the genuine known-side repetition plus the original uninstrumented guarded audit. -/
theorem hidden_le_known_audit (budget : PqxdhDeploymentInterface.Budget)
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let flag ← (hidden setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] ≤
    Pr{let flag ← (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known
      setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] +
    Pr{let flag ← (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit
      setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] := by
  unfold hidden RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit
  refine bind_add _ _ _ _ fun context => ?_
  refine bind_add _ _ _ _ fun profile => ?_
  refine bind_add _ _ _ _ fun candidate => ?_
  cases success : context.2.2.2.1 with
  | none => simp [hiddenAfter,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.knownAfter,success]
  | some started =>
      simp only [hiddenAfter,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.knownAfter,success]
      refine bind_add _ _ _ _ fun cells => ?_
      have point := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling.event_bound
        setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source started.credential)
        selected.val selectedAccept (setup.dh.publicKey context.2.1) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route context.1 context.2.1 candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val profile.pairs profile.publicKey profile.challenge candidate)
        (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1,started.credential.publicKey,serverKeyId⟩))
        ((started.frontend,previous),[]) (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) none budget cells) context.2.2.2.2
        (fun result => DemandRepeated (RegistrationNativeRelatedFamily.input setup.joint setup.dh context.1 context.2.1)
          (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh context.1 (setup.dh.publicKey context.2.1))) candidate
          (serverLog result.2.2))
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.auditRun,
        bind_pure_comp,prEvent_map,decide_eq_true_eq] using point


/-- Two copies of the same original startup-inclusive recovery loss bound the actual initialized hidden-side Server-repeat event, using only the original public adversary budget. -/
theorem hidden_bound (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let flag ← (hidden setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] ≤
      2 * RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  simpa only [two_mul] using (hidden_le_known_audit setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous).trans
    (add_le_add (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known_bound
      setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget bounded selected previous)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit_bound
        setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget bounded selected previous))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hiddenAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hiddenAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden_le_known_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden_le_known_audit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden_bound
