-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrontend
/-! Every actual World effect category is preserved by proof-directed frontend restriction and installation-slot routing. The generic source counts are discharged by literal callback bodies; no environment Frame or complete client resource certificate is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (EnvEffects EffectKind effectKind Slot)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Trusted OnlyWorld restrict Quiet)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env route runFrontend)
variable {n : Nat} {KemSK P A : Type} {source : RegistrationNativeMldsa.Source}

/-- The source frontend effect category agrees with the same World capability; private primitive requests are not World effects. -/
def TrustedEffect (kind : EffectKind) : (Trusted (n := n) (KemSK := KemSK)).Domain → Prop
  | .inl query => effectKind query = kind
  | .inr _ => False

/-- The source capability category is decidable from its public request constructor. -/
instance trustedEffectDecidable (kind : EffectKind) : DecidablePred (TrustedEffect (n := n) (KemSK := KemSK) kind) :=
  fun query => match query with
  | .inl selected => inferInstanceAs (Decidable (effectKind selected = kind))
  | .inr _ => isFalse id

/-- Restricting an actual World-only frontend preserves every source-derived effect bound and all reply continuations. -/
theorem restrict_effect (kind : EffectKind) (work : OracleComp (Trusted (n := n) (KemSK := KemSK)) A)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (cap : Nat) (bounded : work.IsQueryBoundP (TrustedEffect (KemSK := KemSK) kind) cap) :
    (restrict work allowed).IsQueryBoundP (fun query => effectKind query = kind) cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    rw [isQueryBoundP_query_bind_iff] at bounded
    cases query with
    | inl selected =>
      change (liftM ((EnvEffects n).query selected) >>= fun reply =>
        restrict (next reply) (allowed.2 reply)).IsQueryBoundP (fun query => effectKind query = kind) cap
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨by simpa only [TrustedEffect] using bounded.1,
        fun reply => ih reply (allowed.2 reply) _ (bounded.2 reply)⟩
    | inr selected => exact False.elim allowed.1

/-- Installation-slot routing changes only the reference operand and preserves every source-derived World effect count. -/
theorem route_effect (kind : EffectKind) (slot : Option (Slot n)) (work : Env n A) (cap : Nat)
    (bounded : work.IsQueryBoundP (fun query => effectKind query = kind) cap) :
    (simulateQ (route slot) work).IsQueryBoundP (fun query => effectKind query = kind) cap := by
  apply bounded.simulateQ_of_step
  · intro query counted
    cases query with
    | inl coin => simp_all [route, effectKind]
    | inr request => cases request <;> simp_all [route, effectKind]
  · intro query uncounted
    cases query with
    | inl coin => simp_all [route, effectKind]
    | inr request => cases request <;> simp_all [route, effectKind]

/-- The actual two-state frontend wrapper preserves a source-derived effect allowance through restriction, slot routing and local state restoration. -/
theorem frontend_effect (kind : EffectKind) (slot : Option (Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK source A)
    (quiet : Quiet work) (cap : Nat)
    (bounded : ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) kind) cap)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((runFrontend (P := P) slot work quiet).run before).IsQueryBoundP (fun query => effectKind query = kind) cap := by
  simp only [runFrontend, StateT.run, isQueryBoundP_map_iff]
  exact route_effect kind slot _ cap (restrict_effect kind _ (quiet _ _) cap (bounded _ _))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.TrustedEffect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.TrustedEffect
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trustedEffectDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trustedEffectDecidable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.restrict_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.restrict_effect
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.route_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.route_effect
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.frontend_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.frontend_effect
