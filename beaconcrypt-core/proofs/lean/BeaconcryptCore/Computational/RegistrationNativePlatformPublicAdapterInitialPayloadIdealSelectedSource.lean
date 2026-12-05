-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource
/-! The complete actual selected initial record/publication/install client, lowered through literal current World effects and the genuine ordinary CTX reduction, has identical public random laws for equal-length alternatives. Full source World, signer receipts, P and known reduction histories are retained. This local stage equality does not supply the global frozen-J/slot association or root/material/nonce/alias losses. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
variable {n : Nat} {P E : Type}
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial)

noncomputable def client (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : PublicState P) (world : State n) :=
  (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer control initial reference placeholder).run before)).run world

private theorem client_safe (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : PublicState P) (world : State n) :
    AllQueriesSatisfy (client source allocation helper sign writer control reference placeholder initial before world)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed :=
  RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_safe _
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.selected_safe
      source allocation helper sign writer control initial reference placeholder before) world

noncomputable def idealClient (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : PublicState P) (world : State n) :=
  (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.publicHandler
    ((RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.selected source allocation helper sign writer control reference placeholder initial).run before)).run world

/-- The complete literal source stage, with its current World ledger and original receipt/P state, is the constructed public ideal AST. -/
theorem compile_source (initial : RegistrationBoundKeySchedule.PublicInitial) (before : PublicState P) (world : State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile
      (client source allocation helper sign writer control reference placeholder initial before world)
      (client_safe source allocation helper sign writer control reference placeholder initial before world) =
      idealClient source allocation helper sign writer control reference placeholder initial before world :=
  RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_compile _
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.selected_safe
      source allocation helper sign writer control initial reference placeholder before) world

noncomputable def random (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : PublicState P) (world : State n) (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :=
  (fun result => (result.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2)) <$>
    (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)
      (AdaptiveCtxDynamicKnownKeys.wrapped source.crypto
        (client source allocation helper sign writer control reference placeholder initial before world) known)).run history

noncomputable def publicRun (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : PublicState P) (world : State n) (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode)
    ((simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.publicReduction
      (idealClient source allocation helper sign writer control reference placeholder initial before world)).run known)).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project history)

/-- The actual ordinary one-key random endpoint has this exact public ideal law with no supplied source equation, certificate or successful-result premise. -/
theorem source_law (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : PublicState P) (world : State n) (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    random source allocation helper sign writer control reference placeholder decode initial before world known history =
      publicRun source allocation helper sign writer control reference placeholder decode initial before world known history := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.interpretation decode source.crypto
    (client source allocation helper sign writer control reference placeholder initial before world)
    (client_safe source allocation helper sign writer control reference placeholder initial before world) known history
  rw [compile_source] at actual
  exact actual

/-- The whole actual selected-stage ordinary random endpoint has the same full public law for either equal-length private application, including every source failure, refusal and original signing/installation effect. -/
theorem application_equal (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial) (right : Slice U8)
    (same : initial.application.length = right.length) (before : PublicState P) (world : State n)
    (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    random source allocation helper sign writer control reference placeholder decode initial before world known history =
      random source allocation helper sign writer control reference placeholder decode {initial with application := right} before world known history := by
  rw [source_law, source_law]
  unfold publicRun idealClient
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal
    source allocation helper sign writer control reference placeholder initial right same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.compile_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.compile_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.source_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.source_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.application_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.application_equal
