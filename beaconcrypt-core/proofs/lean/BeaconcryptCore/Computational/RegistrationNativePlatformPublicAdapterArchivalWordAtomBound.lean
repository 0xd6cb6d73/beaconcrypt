-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention
/-! Actual Server token history has capacity zero before the exposed getter and one afterward. All Accept outcomes and zero-retain source programs preserve this capacity. This occurrence count neither identifies equal input bytes nor assumes injectivity of root outputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention (atoms)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def Capacity (phase : S → Bool) (before : S × State) : Prop :=
  atoms before.2 ≤ if phase before.1 then 1 else 0

private theorem append_atoms (before after : State) (binding : Binding)
    (history : after.retained = before.retained ++ [binding]) :
    atoms after = atoms before + if binding.root.word = Word.atom then 1 else 0 := by
  simp [atoms, history]

variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (phase : S → Bool)

/-- Every actual receipt-instrumented source program preserves a consumed getter phase. The private receipt book does not alter native/provider query replies. -/
theorem program_phase (law : LocalLaw service (fun before => phase before = true))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S × State) (ready : phase before.1 = true) (result : A × (S × State))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before)) :
    phase result.2.1 = true := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
    (fun current => phase current.1 = true) _ work before ready result supported
  intro query current currentReady actual called
  exact law.preserved query current.1 currentReady (actual.1, actual.2.1)
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query current actual called).1

/-- One complete actual typed Accept keeps the global atom-binding capacity, including refusal, Rust failure and divergence. Only local source query laws occur in this generic helper. -/
theorem typedAccept_bound (law : LocalLaw service (fun before => phase before = true))
    (marked : ∀ key before, ∀ result ∈ support
      ((service (.inr (.inl (.inl (.inr (.inr key)))))).run before), phase result.2 = true)
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (reply : RustM (Option Nat)) (before after : S × State) (bounded : Capacity phase before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    Capacity phase after := by
  have shape := RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_shape service checks packet reply before after supported
  cases initial : phase before.1 with
  | true =>
    have finalPhase := program_phase service phase law _ before initial (reply, after) supported
    have same : atoms after.2 = atoms before.2 := by
      rcases shape with unchanged | ⟨binding, _history, returned⟩
      · simp only [atoms, unchanged]
      · rw [returned] at supported
        exact RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_atoms
          service (fun current => phase current = true) law checks packet binding.handle before after initial supported
    simpa only [Capacity, finalPhase, initial, ite_true, same] using bounded
  | false =>
    have zero : atoms before.2 = 0 := Nat.eq_zero_of_le_zero (by simpa only [Capacity, initial, Bool.false_eq_true, ite_false] using bounded)
    rcases shape with unchanged | ⟨binding, history, returned⟩
    · have afterZero : atoms after.2 = 0 := by simpa only [atoms, unchanged] using zero
      simp only [Capacity, afterZero, Nat.zero_le]
    · have count := append_atoms before.2 after.2 binding history
      by_cases atom : binding.root.word = Word.atom
      · rw [returned] at supported
        obtain ⟨actual, actualHistory, _handle, _packet, consumed, _leaf⟩ :=
          RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention.typedAccept_marked service phase marked
            law.preserved checks packet binding.handle before after supported
        have tail : [binding] = [actual] := List.append_cancel_left (history.symm.trans actualHistory)
        have same : binding = actual := (List.cons.inj tail).1
        have finalPhase := consumed (by simpa only [same] using atom)
        simp only [Capacity, count, zero, atom, ite_true, Nat.zero_add, finalPhase, le_refl]
      · simp only [Capacity, count, zero, atom, ite_false, Nat.zero_add, Nat.zero_le]


/-- Any constructed source program with zero explicit retains keeps the atom capacity, even when it uses the getter, fails or diverges. -/
theorem program_no_retain_bound (law : LocalLaw service (fun before => phase before = true))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (quiet : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.Retains (KemSK := KemSK)) 0)
    (before after : S × State) (reply : A) (bounded : Capacity phase before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before)) :
    Capacity phase after := by
  have unchanged := RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.program_no_retain service work quiet before after reply supported
  have same : atoms after.2 = atoms before.2 := by simp only [atoms, unchanged]
  cases initial : phase before.1 with
  | true =>
    have finalPhase := program_phase service phase law work before initial (reply, after) supported
    simpa only [Capacity, finalPhase, initial, ite_true, same] using bounded
  | false =>
    have zero : atoms before.2 = 0 := Nat.eq_zero_of_le_zero (by simpa only [Capacity, initial, Bool.false_eq_true, ite_false] using bounded)
    simp only [Capacity, same, zero, Nat.zero_le]

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open PqxdhKemIndCca
variable {I P : Type} {base : OracleSpec I}

/-- The literal full Current service supplies every getter/phase law internally. The capacity therefore holds for every actual typed Accept result without a caller no-atom or pending-root premise. -/
theorem current_accept (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (reply : RustM (Option Nat))
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after := by
  apply typedAccept_bound _ (fun current => current.2.1.2.isSome)
    (RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.concrete_law setup ambient selected pairs publicKey challenge candidate)
    _ checks packet reply before after bounded supported
  exact RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.current_getter setup selected pairs publicKey challenge candidate ambient

/-- Every other actual full Current source tree with internally derived zero-retain bill preserves the same capacity. Native/root/KEM effects remain unrestricted. -/
theorem current_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (quiet : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.Retains (KemSK := KemSK)) 0)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) × State)
    (reply : A) (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)) work).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after :=
  program_no_retain_bound _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.concrete_law setup ambient selected pairs publicKey challenge candidate)
    work quiet before after reply bounded supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.typedAccept_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.typedAccept_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_no_retain_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_no_retain_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.current_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.current_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.current_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.current_quiet
