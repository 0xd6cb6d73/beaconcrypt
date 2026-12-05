-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys
/-! Only selected public-hash-input instrumentation is normalized. Nonce use, successful seals, raw/private attempts, replay dictionary, known histories and cache remain literal. Both real and replay handlers respect this quotient on every adaptive request. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys
variable {A : Type}

def erase (before : SourceState) : SourceState :=
  { before with selected := AdaptiveCtxSharedModes.replaceEntryPublic before.selected [] }

/-- The quotient does not erase any state used by nonce admission, real opening or ideal replay. -/
theorem retained (before : SourceState) :
    (erase before).cache = before.cache ∧
    (erase before).selected.1.usedNonces = before.selected.1.usedNonces ∧
    (erase before).selected.1.successfulSeals = before.selected.1.successfulSeals ∧
    (erase before).selected.1.rawAttempts = before.selected.1.rawAttempts ∧
    (erase before).selected.1.privateInputs = before.selected.1.privateInputs ∧
    (erase before).selected.2 = before.selected.2 ∧
    (erase before).others = before.others := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Repeated normalization leaves the same complete retained component state. -/
theorem idempotent (before : SourceState) : erase (erase before) = erase before := rfl

/-- Actual selected and dynamic known requests cannot inspect the prior public-input instrumentation, in either real or ideal mode. -/
theorem query (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (request : Spec.Domain) (before : SourceState) :
    Prod.map id erase <$> (sourceImpl real decode crypto key request).run before =
      Prod.map id erase <$> (sourceImpl real decode crypto key request).run (erase before) := by
  cases request with
  | inl selected =>
    have actual := AdaptiveCtxSharedModes.public_history_step real decode crypto key selected (before.selected, before.cache) []
    have observed := congrArg (Functor.map (fun result => (result.1,
      { before with selected := AdaptiveCtxSharedModes.replaceEntryPublic result.2.1 [], cache := result.2.2 }))) actual
    simp only [AdaptiveCtxSharedModes.target_run, AdaptiveCtxSharedModes.replacePublic,
      AdaptiveCtxSharedModes.replaceEntryPublic, Functor.map_map, Prod.map, id_eq] at observed
    simp only [sourceImpl, StateT.run, bind_pure_comp, Functor.map_map, Prod.map, id_eq,
      erase, AdaptiveCtxSharedModes.replaceEntryPublic]
    convert observed using 1 <;> rfl
  | inr known =>
    simp only [sourceImpl, StateT.run, bind_pure_comp, Functor.map_map, Prod.map, id_eq,
      erase, AdaptiveCtxSharedModes.replaceEntryPublic]

noncomputable def quotient (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT SourceState ProbComp) := fun request before =>
  Prod.map id erase <$> (sourceImpl real decode crypto key request).run before

/-- The public-input quotient composes through every adaptive program while retaining complete nonce, ciphertext, raw and private replay histories. -/
theorem program (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (before : SourceState) :
    Prod.map id erase <$> (simulateQ (sourceImpl real decode crypto key) work).run before =
      (simulateQ (quotient real decode crypto key) work).run (erase before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ erase (query real decode crypto key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.idempotent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.program
