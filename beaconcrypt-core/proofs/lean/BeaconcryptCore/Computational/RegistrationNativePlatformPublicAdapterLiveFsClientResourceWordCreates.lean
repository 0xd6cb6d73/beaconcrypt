-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual private Word-pool creation counts are transported from the existing source capability compiler. This does not infer distinct keys or outputs from separate creation positions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Actual" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "SourceCreate" => RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) RegistrationNativeKemBeaconFootprint.Kind.create
/-- The literal private-pool creation leaf, counted by chronological calls rather than key bytes. -/
def Creates : (WordSpec).Domain → Prop
  | .inr (.inl (.inl (.inr (.inl .create)))) => True
  | _ => False
instance createsDecidable : DecidablePred (Creates (n := n) (source := source) (E := E) (KemSK := KemSK)) := fun query => by
  unfold Creates
  split <;> infer_instance

private theorem restrict_query (query : (Actual).Domain)
    (next : (Actual).Range query → OracleComp Actual Value)
    (allowed : (liftM ((Actual).query query) >>= next).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict (liftM ((Actual).query query) >>= next) allowed =
      liftM ((RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩) >>= fun reply =>
        RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict (next reply)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

private theorem restrict_bound (work : OracleComp Actual Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)))
    (cap : Nat) (bounded : work.IsQueryBoundP SourceCreate cap) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict work allowed).IsQueryBoundP
      (fun query => SourceCreate query.val) cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [restrict_query, isQueryBoundP_query_bind_iff]
    exact ⟨bounded.1, fun reply => ih reply _ _ (bounded.2 reply)⟩
private theorem word_leaf
    (selected : (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery selected).IsQueryBoundP
      (Creates (n := n) (source := source) (E := E) (KemSK := KemSK))
      (if SourceCreate selected.val then 1 else 0) := by
  rcases selected with ⟨(query | (poolQuery | key)) | (rootRequest | publicQuery), valid⟩
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Creates,
      RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate,
      RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases poolQuery with
    | create | reveal handle => simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Creates,
        RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate,
        RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate,
        RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
    | decapsulate handle ciphertext => exact False.elim valid
  · exact False.elim valid
  · exact False.elim valid
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Creates,
      RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate,
      isQueryBoundP_query_iff]

/-- Literal native compilation retains the actual source's private creation allowance. -/
theorem literal_bound (work : OracleComp Actual Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)))
    (cap : Nat) (bounded : work.IsQueryBoundP SourceCreate cap) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed).IsQueryBoundP
      (Creates (n := n) (source := source) (E := E) (KemSK := KemSK)) cap :=
  (restrict_bound work allowed cap bounded).simulateQ_of_step
    (fun query marked => by simpa only [marked, ite_true] using word_leaf (n := n) (source := source) (E := E) query)
    (fun query unmarked => by simpa only [unmarked, ite_false] using word_leaf (n := n) (source := source) (E := E) query)

/-- The actual complete typed Word constructor makes at most one private-pool creation, on every reply path. -/
theorem create_bound {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire
      (.inr (.create edPin mlPin keyId))).IsQueryBoundP (Creates (KemSK := KemSK)) 1 :=
  literal_bound _ _ 1 (by
    simpa [RegistrationNativeRawAdapter.kind] using (RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step
      (n := n) (source := source) (E := E) setup checks wire .create (.inr (.create edPin mlPin keyId))))

/-- Universal kernel classification of the literal creation leaf, excluding a vacuous counter predicate. -/
theorem creates_iff (query : (WordSpec).Domain) :
    Creates (n := n) (source := source) (E := E) (KemSK := KemSK) query ↔
      query = .inr (.inl (.inl (.inr (.inl .create)))) := by
  unfold Creates
  split <;> simp_all

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.createsDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.createsDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.create_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.create_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.creates_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.creates_iff

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.restrict_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.word_leaf]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.create_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler]
