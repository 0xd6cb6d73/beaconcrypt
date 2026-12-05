-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal

/-! The complete unfiltered Server material dispatch projects to the literal current native branch without a nonce-freshness premise. The operational source journal remains available separately; this projection gives no nonce or alias probability bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Reference Choice)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View project publicProject actualView world realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom publication record following)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {P E A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lower_native (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (evaluate realEffects work).run (publicProject before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.lower_source decode crypto key work before

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every unfiltered material branch is the literal current source, including selected repeated nonces; full native receipts, platform, World ledger and cache remain. -/
theorem branch_native
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (decode : RawDecoder) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (key : CtxKey)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial
              (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice))).run
                (publicProject before) := by
  cases choice with
  | known output =>
    have actual := lower_native decode source.crypto key
      (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
        control initial (.known output)) before
    have observed := congrArg (Functor.map (fun result => (some result.1, result.2))) actual
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known,
      RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice,
      (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq] using observed
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left same,
        RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice]
      exact RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.selected_source
        source view failure allocation erased helper sign writer converted length decode control initial reference placeholder key before
    · have actual := lower_native decode source.crypto key
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩)) before
      have observed := congrArg (Functor.map (fun result => (some result.1, result.2))) actual
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other,
        RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice,
        (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq] using observed

/-- The checked source branch cannot set the private nonce stop, and it preserves an earlier stop through every native refusal, failure or divergence. -/
theorem dispatch_native
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (decode : RawDecoder) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (key : CtxKey)
    (before : (PublicState P × Bool) × State n) :
    (fun result => (result.1, ((result.2.1.1, result.2.1.2), project result.2.2))) <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice)).run before =
      (fun result => (result.1, ((result.2.1, before.1.2), result.2.2))) <$>
        (evaluate realEffects
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial
              (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice))).run
                (publicProject (before.1.1, before.2)) := by
  have actual := branch_native source view failure allocation erased helper sign writer converted length decode
    selectedSlot knownKeys control initial placeholder choice key (before.1.1, before.2)
  have observed := congrArg (Functor.map (fun result => match result.1 with
    | none => ((.ok (.Err control) : RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))), ((result.2.1, true), result.2.2))
    | some value => (value, ((result.2.1, before.1.2), result.2.2)))) actual
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, evaluate, StateT.run,
    simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, publicProject] at observed ⊢
  convert observed using 1
  congr 1
  funext result
  cases result.1.1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.branch_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.branch_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.dispatch_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.dispatch_native
