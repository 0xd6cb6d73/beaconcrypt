-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped
/-! Literal Word compilation transports the exact native fee ledger without changing any permitted source callback or reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
local notation "Actual" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)
/-- Source ambient fees; literal pool births/reveals and public HMAC have their separate ledgers. -/
def actualCost (qSign : Nat) (caps : Caps) : (Actual).Domain → Nat
  | .inl (.inl query) => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost qSign caps query
  | _ => 0
private theorem restrict_query (query : (Actual).Domain)
    (next : (Actual).Range query → OracleComp Actual Value)
    (allowed : (liftM ((Actual).query query) >>= next).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict (liftM ((Actual).query query) >>= next) allowed =
      liftM ((RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩) >>= fun reply =>
        RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict (next reply)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl


private theorem restrict_bound (qSign : Nat) (caps : Caps) (work : OracleComp Actual Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)))
    (cap : Nat) (bounded : Weighted (actualCost qSign caps) work cap) :
    Weighted (fun query => actualCost qSign caps query.val)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict work allowed) cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    rw [Weighted, isQueryBound_query_bind_iff] at bounded
    simp only [restrict_query, Weighted, isQueryBound_query_bind_iff]
    exact ⟨bounded.1, fun reply => ih reply _ _ (bounded.2 reply)⟩


private theorem word_leaf (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (selected : (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery selected) (actualCost qSign caps selected.val) := by
  rcases selected with ⟨(query | (poolQuery | key)) | (rootRequest | publicQuery), valid⟩
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      actualCost, Weighted, isQueryBound_query_iff]
  · cases poolQuery with
    | create | reveal handle =>
      simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
        actualCost, Weighted, isQueryBound_query_iff]
    | decapsulate handle ciphertext => exact False.elim valid
  · exact False.elim valid
  · exact False.elim valid
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      actualCost, Weighted, isQueryBound_query_iff]
/-- An internal source fee proof transports through the exact literal compiler, including all possible replies. -/
theorem compile_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (work : OracleComp Actual Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)))
    (cap : Nat) (bounded : Weighted (actualCost qSign caps) work cap) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed) cap :=
  PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ _ cap
    (restrict_bound qSign caps work allowed cap bounded) (word_leaf qSign caps qEncap)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery]
