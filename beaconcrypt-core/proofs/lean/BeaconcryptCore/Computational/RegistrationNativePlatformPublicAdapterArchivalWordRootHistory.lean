-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook
/-! Local actual provider queries retain the exact ordered original Word root history. These source transition facts support occurrence-based token/read alignment without identifying equal output roots. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory
open PqxdhKemIndCca
variable {I KemSK T : Type} {base : OracleSpec I}

private theorem old_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup other selected pairs publicKey challenge candidate query).run before)) :
    result.2.2.2 = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace
      (before.1, before.2.1) query result.1 before.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic, StateT.run, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  rfl

/-- Every selected or ordinary primitive query retains precisely the original ordered root-history update; ordinary encapsulation adds no root receipt. -/
theorem kernel_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic setup other selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.2.2 = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace
      (before.1, before.2.1) query result.1 before.2.2 := by
  rcases query with (otherQuery | (poolQuery | key)) | request
  · exact old_history setup other selected pairs publicKey challenge candidate _ before result supported
  · exact old_history setup other selected pairs publicKey challenge candidate _ before result supported
  · cases exposed with
    | true => exact old_history setup other selected pairs publicKey challenge candidate _ before result supported
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
        Bool.false_eq_true, ite_false, StateT.run_lift, bind_pure_comp, Functor.map_map, support_map] at supported
      obtain ⟨actual, _called, same⟩ := supported
      cases same
      rfl
  · exact old_history setup other selected pairs publicKey challenge candidate _ before result supported

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {E P : Type}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev TraceState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

def traceStep (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query →
      List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK) →
      List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK) :=
  match query with
  | .inr (.inl kernel) => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace
      (before.1, before.2.1) kernel
  | _ => fun _ past => past

/-- The complete higher Current service updates only its exact reached root history, retaining all native/platform effects in the same transition. -/
theorem query_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × TraceState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.2.2 = traceStep before query result.1 before.2.2 := by
  rcases query with ambientQuery | (kernel | publicQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    rfl
  · exact kernel_history setup (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
      selected pairs publicKey challenge candidate exposed kernel before result supported
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.kernel_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.kernel_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.query_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.query_history

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory
