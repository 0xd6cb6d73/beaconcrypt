-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
/-! Later actual Server agreement roots contain literal KEM words. Generic local query support laws are instantiated internally by the concrete full Current provider; source input/root injectivity is never used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom
open RegistrationNativeSecretWord (Word)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

structure LocalLaw
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (good : S → Prop) : Prop where
  preserved : ∀ query before, good before → ∀ result ∈ support ((service query).run before), good result.2
  getter : ∀ key before, good before → ∀ result ∈ support
    ((service (.inr (.inl (.inl (.inr (.inr key)))))).run before), result.1.2 ≠ Word.atom

def ReplySafe (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query → Prop := match query with
  | (.encapsulate _, _) => fun reply => match reply with | .None => True | .Some pair => pair.2 ≠ Word.atom
  | (.decapsulate _, _) => fun reply => match reply with | .None => True | .Some word => word ≠ Word.atom
  | _ => fun _ => True

/-- Actual per-query source invariant preservation composes through arbitrary adaptive native, root, Current and probability effects. -/
theorem program_ready
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (good : S → Prop) (law : LocalLaw service good)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S) (ready : good before) (result : A × S)
    (supported : result ∈ support ((simulateQ service work).run before)) : good result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query service good law.preserved work before ready result supported

/-- Literal Server routing excludes atom replies after first use; its actual native request log and every key-check/refusal branch remain in the same source run. -/
theorem agreement_safe
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (good : S → Prop) (law : LocalLaw service good) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (before : S) (ready : good before)
    (result : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query × S)
    (supported : result ∈ support ((simulateQ service
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before)) :
    good result.2 ∧ ReplySafe query result.1 := by
  refine ⟨program_ready service good law _ before ready result supported, ?_⟩
  rcases query with ⟨request, word⟩
  cases request
  all_goals try exact True.intro
  case encapsulate key =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
      simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨logged, loggedCall, continued⟩ := supported
    have afterLog := program_ready service good law _ before ready logged loggedCall
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at continued
    cases key <;> dsimp only at continued
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
      cases continued
      exact True.intro
    · split at continued
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
          simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
          StateT.run_map, support_map] at continued
        obtain ⟨actual, called, same⟩ := continued
        cases same
        exact law.getter _ logged.2 afterLog actual called
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
        exact True.intro
  case decapsulate ciphertext =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
      simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨logged, _loggedCall, continued⟩ := supported
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    cases continued
    exact True.intro

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I P : Type} {base : OracleSpec I}

/-- The actual full Current/root-trace provider constructs the later-phase source laws internally. No caller service frame or no-atom security premise is supplied. -/
theorem concrete_law (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    LocalLaw (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      (fun before => before.2.1.2.isSome) := by
  constructor
  · intro query before ready result supported
    rw [RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_phase setup selected pairs publicKey challenge candidate
      ambient query before ready result supported]
    exact ready
  · exact RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_getter setup selected pairs publicKey challenge candidate ambient

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.program_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.program_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.agreement_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.agreement_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.concrete_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.concrete_law
