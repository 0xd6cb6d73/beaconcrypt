-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBundleFrame
/-! Original literal callbacks emit no root observations. This is derived from their actual proof-directed compiler, including public KEM and HMAC leaves, rather than supplied as a callback premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK E Value : Type}
local notation "LiteralSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "ActualSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "observe" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "wordQuery" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery
  (n := n) (source := source) (E := E) (KemSK := KemSK)

private theorem observe_literal_query (query : (LiteralSpec).Domain)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ observe (wordQuery query)).run past = (fun value => (value, past)) <$> wordQuery query :=
  match query with
  | ⟨.inl (.inl _), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run, bind_pure_comp]
      rfl
  | ⟨.inl (.inr (.inl .create)), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run, bind_pure_comp]
      rfl
  | ⟨.inl (.inr (.inl (.reveal _))), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run, bind_pure_comp]
      rfl
  | ⟨.inl (.inr (.inl (.decapsulate _ _))), valid⟩ => False.elim valid
  | ⟨.inl (.inr (.inr _)), valid⟩ => False.elim valid
  | ⟨.inr (.inl _), valid⟩ => False.elim valid
  | ⟨.inr (.inr _), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run, bind_pure_comp]
      rfl

private theorem observe_literal_program (work : OracleComp LiteralSpec Value)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ observe (simulateQ wordQuery work)).run past =
      (fun value => (value, past)) <$> simulateQ wordQuery work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [observe_literal_query]
      simp only [bind_map_left, ih, map_bind]

theorem observe_literal (work : OracleComp ActualSpec Value)
    (safe : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)))
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ observe (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work safe)).run past =
      (fun value => (value, past)) <$> RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work safe :=
  observe_literal_program (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict work safe) past

variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (wire : RegistrationNativeWire.Wire)

theorem observe_typed_literal (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ observe (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run past =
      (fun value => (value, past)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query := by
  cases query with
  | inl coin =>
      exact observe_literal _
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire (.inl coin) allowed) past
  | inr command =>
      cases command <;> try exact False.elim allowed
      all_goals
        exact observe_literal _
          (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire _ allowed) past

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observe_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observe_literal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observe_typed_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observe_typed_literal
