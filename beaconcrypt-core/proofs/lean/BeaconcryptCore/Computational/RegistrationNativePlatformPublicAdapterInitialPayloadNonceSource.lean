-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal
/-! Private monotone source nonce-event instrumentation. Checked calls preserve the original component; unfiltered sealing executes the actual functional AEAD/hash and full source journal. The client never receives the added flag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
abbrev State := SourceState × Bool

def reused (query : Spec.Domain) (before : SourceState) : Bool :=
  match query with
  | .inl (.inl (.inr (.inr input))) => decide (input.nonce ∈ before.selected.1.usedNonces)
  | _ => false

def stamp (query : Spec.Domain) (before : State) (result : Spec.Range query × SourceState) :
    Spec.Range query × State := (result.1, (result.2, before.2 || reused query before.1))

noncomputable def component (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT SourceState ProbComp)
  | .inl (.inl (.inr (.inr input))) => fun before =>
      (fun result => (some result.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input result.1 result.2)) <$>
        (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
  | query => sourceImpl true decode crypto key query

noncomputable def checked (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT State ProbComp) := fun query before =>
  stamp query before <$> (sourceImpl true decode crypto key query).run before.1

noncomputable def unfiltered (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT State ProbComp) := fun query before =>
  stamp query before <$> (component decode crypto key query).run before.1

def mask {A : Type} (result : A × State) : Option (A × State) := if result.2.2 then none else some result

/-- Erasing the private bad flag recovers the original checked component on every query and native reply shape. -/
theorem checked_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : State) :
    Prod.map id Prod.fst <$> (checked decode crypto key query).run before =
      (sourceImpl true decode crypto key query).run before.1 := by
  simp only [checked, StateT.run, Functor.map_map, stamp, Prod.map, id_eq]
  exact id_map _


/-- Masking the genuine nonce event gives the same evaluated one-query law. Extra native randomness on a bad seal is discarded semantically, while every good query keeps its full exact reply and source state. -/
theorem masked_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : State) :
    mask <$> (checked decode crypto key query).run before =ᵈ
      mask <$> (unfiltered decode crypto key query).run before := by
  rcases query with ((coin | (hash | input)) | raw) | known
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
  · by_cases used : input.nonce ∈ before.1.selected.1.usedNonces
    · have actual := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat decode crypto key input before.1 used
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query, StateT.run] at actual
      simp only [checked, unfiltered, component, StateT.run, actual, Functor.map_map, map_pure,
        mask, stamp, reused, used, decide_true, Bool.or_true, ite_true]
      exact (OracleComp.EvalDistEq.map_const _ none).symm
    · have actual := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh decode crypto key input before.1 used
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query, StateT.run, bind_pure_comp] at actual
      simp only [checked, unfiltered, component, StateT.run, actual]
      exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl


/-- The checked component never clears an earlier genuine nonce-event receipt, through any supported reply. -/
theorem checked_bad (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : State) (marked : before.2 = true)
    (result : Spec.Range query × State) (supported : result ∈ support ((checked decode crypto key query).run before)) :
    result.2.2 = true := by
  simp only [checked, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  simp only [stamp, marked, Bool.true_or]

/-- The unfiltered actual source retains every earlier genuine nonce-event receipt, including later native failures. -/
theorem unfiltered_bad (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : State) (marked : before.2 = true)
    (result : Spec.Range query × State) (supported : result ∈ support ((unfiltered decode crypto key query).run before)) :
    result.2.2 = true := by
  simp only [unfiltered, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  simp only [stamp, marked, Bool.true_or]

/-- The private nonce receipt adds no query or public reply to the existing checked experiment, on every complete adaptive program. -/
theorem checked_program {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (before : State) :
    Prod.map id Prod.fst <$> (simulateQ (checked decode crypto key) work).run before =
      (simulateQ (sourceImpl true decode crypto key) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (checked_query decode crypto key) work before

/-- Erasing the genuine-event flag gives the unfiltered source component on every native query. -/
theorem unfiltered_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (before : State) :
    Prod.map id Prod.fst <$> (unfiltered decode crypto key query).run before =
      (component decode crypto key query).run before.1 := by
  simp only [unfiltered, StateT.run, Functor.map_map, stamp, Prod.map, id_eq]
  exact id_map _

/-- The unfiltered source event instrumentation erases through the entire original adaptive program and every terminal result. -/
theorem unfiltered_program {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (before : State) :
    Prod.map id Prod.fst <$> (simulateQ (unfiltered decode crypto key) work).run before =
      (simulateQ (component decode crypto key) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (unfiltered_query decode crypto key) work before

/-- The unfiltered selected-seal request is the actual source functional AEAD/commitment and its complete journal, with no nonce admission check. -/
theorem component_seal (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : SourceState) :
    (simulateQ (component decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)).run before =
      (fun result => (some result.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input result.1 result.2)) <$>
        (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query, component, StateT.run]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.masked_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.masked_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component_seal
