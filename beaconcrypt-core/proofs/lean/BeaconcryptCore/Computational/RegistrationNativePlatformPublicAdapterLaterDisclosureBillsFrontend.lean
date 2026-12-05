-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsHash
import BeaconcryptCore.Computational.RegistrationAuthenticationHashBounds
/-! Hash counts survive the actual World-only frontend restriction and hidden-slot routing. These are local compiler facts for the Finish source continuations, together with the exact incoming Init authentication hash allowance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (EnvEffects Slot effectKind)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Trusted OnlyWorld restrict Quiet)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env route runFrontend)
variable {n : Nat} {KemSK P A : Type} {source : RegistrationNativeMldsa.Source}

/-- Shared hashes of an actual trusted Beacon frontend; KEM requests and other World effects are not hash requests. -/
def TrustedHash : (Trusted (n := n) (KemSK := KemSK)).Domain → Prop
  | .inl query => Hash query
  | .inr _ => False

/-- The trusted hash tag is decidable from the public request constructor. -/
instance trustedHashDecidable : DecidablePred (TrustedHash (n := n) (KemSK := KemSK)) := fun query => by
  cases query with
  | inl selected => exact hashDecidable selected
  | inr selected => simp only [TrustedHash]; infer_instance

/-- Proof-directed World restriction retains the exact hash allowance of every all-reply source continuation. -/
theorem restrict_hash (work : OracleComp (Trusted (n := n) (KemSK := KemSK)) A)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (cap : Nat) (bounded : work.IsQueryBoundP (TrustedHash (KemSK := KemSK)) cap) :
    (restrict work allowed).IsQueryBoundP Hash cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    rw [isQueryBoundP_query_bind_iff] at bounded
    cases query with
    | inl selected =>
      change (liftM ((EnvEffects n).query selected) >>= fun reply =>
        restrict (next reply) (allowed.2 reply)).IsQueryBoundP Hash cap
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨by simpa only [TrustedHash] using bounded.1,
        fun reply => ih reply (allowed.2 reply) _ (bounded.2 reply)⟩
    | inr selected => exact False.elim allowed.1

/-- Slot routing changes installation references only and preserves every actual shared-hash count. -/
theorem route_hash (slot : Option (Slot n)) (work : Env n A) (cap : Nat)
    (bounded : work.IsQueryBoundP Hash cap) :
    (simulateQ (route slot) work).IsQueryBoundP Hash cap := by
  apply bounded.simulateQ_of_step
  · intro query counted
    cases query with
    | inl coin => exact False.elim counted
    | inr request => cases request <;> simp_all [route, Hash]
  · intro query uncounted
    cases query with
    | inl coin => simp [route, Hash]
    | inr request => cases request <;> simp_all [route, Hash]

/-- The actual external frontend keeps its source-derived hash allowance after restriction and slot routing. -/
theorem frontend_hash (slot : Option (Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK source A)
    (quiet : Quiet work) (cap : Nat)
    (bounded : ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (TrustedHash (KemSK := KemSK)) cap) :
    HashBound (runFrontend (P := P) slot work quiet) cap := by
  intro before
  simp only [runFrontend, StateT.run, isQueryBoundP_map_iff]
  exact route_hash slot _ cap (restrict_hash _ (quiet _ _) cap (bounded _ _))

attribute [local irreducible] RegistrationAuthenticationExecutor.begin RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

/-- Actual incoming Init authentication has one possible shared transcript hash; every classical verification is pure. -/
theorem authentication_hash (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet).IsQueryBoundP Hash 1 := by
  have actual : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet =
      RegistrationAuthenticationCompiler.program crypto verify pin packet := by
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv RegistrationAuthenticationCompiler.program
    apply congrArg (fun callbacks => simulateQ callbacks (RegistrationAuthenticationExecutor.begin pin packet))
    funext query
    cases query <;> rfl
  rw [actual]
  have counted := RegistrationAuthenticationHashBounds.program_bound (n := n) crypto verify pin packet .hash
  simp only [ite_true] at counted
  apply (isQueryBoundP_congr_pred (p := fun query => effectKind query = .hash) (p' := Hash)
    (fun query => by cases query with
      | inl coin => simp [Hash, effectKind]
      | inr request => cases request <;> simp [Hash, effectKind])).mp
  exact counted
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.TrustedHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.TrustedHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trustedHashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trustedHashDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.restrict_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.restrict_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.route_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.route_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.frontend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.frontend_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.authentication_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.authentication_hash
