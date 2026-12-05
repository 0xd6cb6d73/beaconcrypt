-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxPrivateBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown
/-! Shared initial-key hash work separates explicit public hashes from actual private initial attempts. Known-key calls are conservatively billed as attempts even if they return None or parse no ciphertext; an effect-ledger increment is not used as a substitute for a source query count. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute
open AdaptiveCtxDynamicKnownKeys
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {A : Type}

def PublicHash : Spec.Domain → Prop
  | .inl (.inl (.inr (.inl _))) => True
  | _ => False

instance : DecidablePred PublicHash := fun query => by
  rcases query with ((coin | (hash | input)) | raw) | known <;> simp only [PublicHash] <;> infer_instance

/-- Every actual hash route is either an explicit selected public hash or a known-key initial attempt. -/
theorem route (query : Spec.Domain) (counted : HashRoute query) : PublicHash query ∨ IsPrivate query := by
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [HashRoute, AdaptiveCtxQueryBounds.SourceHash, PublicHash, IsPrivate]

private theorem union_bound {Result I : Type} {spec : OracleSpec I} (adversary : OracleComp spec Result)
    (left right : spec.Domain → Prop) [DecidablePred left] [DecidablePred right]
    (qLeft qRight : ℕ) (hl : adversary.IsQueryBoundP left qLeft)
    (hr : adversary.IsQueryBoundP right qRight) :
    adversary.IsQueryBoundP (fun query => left query ∨ right query) (qLeft + qRight) := by
  induction adversary using OracleComp.inductionOn generalizing qLeft qRight with
  | pure _ => trivial
  | query_bind query rest ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hl hr ⊢
    refine ⟨?_, ?_⟩
    · by_cases hleft : left query <;> by_cases hright : right query
      all_goals simp only [hleft, hright, not_true_eq_false, false_or, not_false_eq_true, true_or] at hl hr ⊢
      all_goals omega
    · intro answer
      refine (ih answer _ _ (hl.2 answer) (hr.2 answer)).mono ?_
      by_cases hleft : left query <;> by_cases hright : right query
      all_goals simp only [hleft, hright, not_true_eq_false, false_or, not_false_eq_true, true_or, ite_true, ite_false] at hl hr ⊢
      all_goals omega


/-- Both ledgers cover the complete adaptive source query tree, including failed known-key calls and malformed requests. -/
theorem program (work : OracleComp Spec A) (publicCap privateCap : Nat)
    (publicBound : work.IsQueryBoundP PublicHash publicCap)
    (privateBound : work.IsQueryBoundP IsPrivate privateCap) :
    work.IsQueryBoundP HashRoute (publicCap + privateCap) :=
  OracleComp.IsQueryBoundP.of_imp (route · ·)
    (union_bound work PublicHash IsPrivate publicCap privateCap publicBound privateBound)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute.route' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute.route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashRoute.program
