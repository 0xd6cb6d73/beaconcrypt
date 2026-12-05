-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory
/-! The ordinary real CTX leaf is the original source primitive on the same authoritative cache, augmented only by the selected nonce-attempt stop. The source interpreter owns all key bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory (project afterNonces)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (decoder)
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls (payloadWriter)

variable {P E : Type}

abbrev Private := List NonceOutput × CtxRomAuth.CtxRO.QueryCache

/-- The refusal predicate uses only actual selected nonce attempts and public AD admission. -/
noncomputable def repeats (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (used : List NonceOutput) : Bool := by
  classical
  exact if input.context.associatedData.length = 151 then
    match input.material with
    | .hidden nonce => decide (nonce ∈ used)
    | .known _ => false
  else false

private theorem repeats_projection
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated input before =
      repeats input (project before).1 := rfl

/-- Native source opening leaves all selected sealing nonces unchanged. -/
noncomputable def opening (crypto : Pqxdh.Crypto) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) : StateT Private ProbComp (Option Pqxdh.Bytes) := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$>
    (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxSourceOpen.romAdapter crypto)
      (RawCtxSourceOpen.openInput (RawCtxInterpretedArguments.toOpenInput
        (RawCtxInterpretedArguments.mapInput (interpret key) input))))).run before.2

/-- Native payload protection preserves exact cache effects, with reuse represented by the same explicit analysis stop. -/
noncomputable def sealing (crypto : Pqxdh.Crypto) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    StateT Private ProbComp RawCtxSelectedMessageSealing.SealResult := fun before =>
  if repeats input before.1 then pure (.repeatedNonce, before)
  else (fun result => (.completed result.1, (afterNonces input before.1, result.2))) <$>
    (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter)
      (RawCtxSourceSeal.sealInput (RawCtxInterpretedArguments.toSealInput
        (RawCtxInterpretedArguments.mapInput (interpret key) input))))).run before.2

/-- This exact opening projection has no admission or source premise. -/
theorem opening_source (slot : Nat) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call slot input)).run before =
      (opening crypto key input).run (project before) :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.opening slot key input crypto before

/-- The entire sealing source transition has no freshness, AD-width or successful-writer premise. -/
theorem sealing_source (crypto : Pqxdh.Crypto) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto payloadWriter input)).run before =
      (sealing crypto key input).run (project before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.sealing, repeats_projection]
  rfl

abbrev OpeningSpec := (Nat × RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) →ₒ Option Pqxdh.Bytes
abbrev SealingSpec := RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext →ₒ RawCtxSelectedMessageSealing.SealResult
abbrev BaseSpec := RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec + (OpeningSpec + SealingSpec)

/-- These are exactly the real opaque cell/open/seal methods before external frame writing. -/
noncomputable def actualBase (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput) :
    QueryImpl BaseSpec (StateT AdaptiveCtxDynamicKnownKeys.SourceState ProbComp)
  | .inl query => fun before => (fun reply => (reply, before)) <$>
      RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation source start cells stop target query
  | .inr (.inl (slot, input)) => simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder source.crypto key)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call slot input)
  | .inr (.inr input) => simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder source.crypto key)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call source.crypto payloadWriter input)

/-- The corresponding source methods retain only the authoritative cache and selected nonce-attempt history. -/
noncomputable def sourceBase (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput) :
    QueryImpl BaseSpec (StateT Private ProbComp)
  | .inl query => fun before => (fun reply => (reply, before)) <$>
      RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation source start cells stop target query
  | .inr (.inl (_, input)) => opening source.crypto key input
  | .inr (.inr input) => sealing source.crypto key input

/-- Every reached concrete method preserves the complete projected state; no equation is supplied for any source callback. -/
theorem base_query (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput)
    (request : BaseSpec.Domain) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$> (actualBase source start cells stop target key request).run before =
      (sourceBase source start cells stop target key request).run (project before) := by
  cases request with
  | inl query =>
    simp only [actualBase, sourceBase, StateT.run, Functor.map_map, Prod.map_def, id_eq]
  | inr request => cases request with
    | inl pair => exact opening_source pair.1 source.crypto key pair.2 before
    | inr input => exact sealing_source source.crypto key input before

/-- The exact native source projection holds through an arbitrary adaptive sequence of concrete cell/open/seal methods. -/
theorem base_program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput)
    {Value : Type} (work : OracleComp BaseSpec Value) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$> (simulateQ (actualBase source start cells stop target key) work).run before =
      (simulateQ (sourceBase source start cells stop target key) work).run (project before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project
    (base_query source start cells stop target key) work before

abbrev Spec := BaseSpec + (RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.WriterSpec + (Unit →ₒ Unit))

private theorem lift_map {A B : Type} (f : A → B) (work : ProbComp A) :
    f <$> (StateT.lift work : StateT P ProbComp A) = (StateT.lift (f <$> work) : StateT P ProbComp B) := by
  apply StateT.ext
  intro previous
  rw [StateT.run_map, StateT.run_lift, StateT.run_lift]
  simp only [bind_pure_comp, Functor.map_map]

/-- Actual methods and the actual platform writer operate in the same external state. -/
noncomputable def actual (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl Spec (StateT AdaptiveCtxDynamicKnownKeys.SourceState (StateT P ProbComp))
  | .inl query => fun before => StateT.lift ((actualBase source start cells stop target key query).run before)
  | .inr (.inl frame) => fun before => do
      let reply ← RegistrationNativePlatformOrdinaryWriter.write reserve frame
      pure (reply, before)
  | .inr (.inr ()) => pure ()

/-- The native source counterpart keeps every allocator effect and the same selected nonce stop. -/
noncomputable def native (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl Spec (StateT Private (StateT P ProbComp))
  | .inl query => fun before => StateT.lift ((sourceBase source start cells stop target key query).run before)
  | .inr (.inl frame) => fun before => do
      let reply ← RegistrationNativePlatformOrdinaryWriter.write reserve frame
      pure (reply, before)
  | .inr (.inr ()) => pure ()

/-- Reached native method, writer and charge leaves preserve the exact projected state, including external writer rejection poststates. -/
theorem query (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (request : Spec.Domain) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$> (actual source start cells stop target key reserve request).run before =
      (native source start cells stop target key reserve request).run (project before) := by
  cases request with
  | inl request =>
    change Prod.map id project <$>
      (StateT.lift ((actualBase source start cells stop target key request).run before) : StateT P ProbComp _) =
      (StateT.lift ((sourceBase source start cells stop target key request).run (project before)) : StateT P ProbComp _)
    rw [lift_map, base_query]
  | inr request => cases request with
    | inl frame =>
      apply StateT.ext
      intro previous
      simp only [actual, native, StateT.run, bind_pure_comp, Functor.map_map, Prod.map_def, id_eq]
    | inr marker => cases marker; rfl

/-- Every adaptive ordinary method/writer program preserves the exact native result, shared nonce/cache state and whole platform allocator state. -/
theorem program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (key : RootOutput)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    {Value : Type} (work : OracleComp Spec Value) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$> (simulateQ (actual source start cells stop target key reserve) work).run before =
      (simulateQ (native source start cells stop target key reserve) work).run (project before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project
    (query source start cells stop target key reserve) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.repeats' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.repeats

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sealing_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.actualBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.actualBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sourceBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sourceBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.opening_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.opening]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.sealing_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.sealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.actualBase includes [BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.actual includes [BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.native includes [BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.base_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeMethods.query]
