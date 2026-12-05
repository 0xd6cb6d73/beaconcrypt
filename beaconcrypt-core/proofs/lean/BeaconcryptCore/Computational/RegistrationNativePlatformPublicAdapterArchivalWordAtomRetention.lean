-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask
/-! An atom-root retained token implies actual getter consumption in the same complete callback. A literalized service agrees exactly on unused-phase executions, and its fresh controller cannot create an atom-root binding. The argument has zero loss and uses no input/root injectivity or caller pending-root equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding)
open RegistrationNativePlatformPublicAdapterArchivalWordAtomMask (wrapped literal)
open RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad (mask)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

private theorem support_of_same {B : Type} {left right : ProbComp B} (same : left =ᵈ right) (value : B)
    (supported : value ∈ support left) : value ∈ support right := by
  rw [mem_support_iff_prEvent_ne_zero]
  rw [← same.prEvent_eq (fun result => result = value)]
  exact prEvent_ne_zero_of_mem_support supported

variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (phase : S → Bool)

/-- Every newly retained atom-root binding has actually consumed the getter. The source laws are local query support facts, later instantiated internally by the actual full Current service. -/
theorem typedAccept_marked
    (marked : ∀ key before, ∀ result ∈ support
      ((service (.inr (.inl (.inl (.inr (.inr key)))))).run before), phase result.2 = true)
    (preserved : ∀ query before, phase before = true → ∀ result ∈ support ((service query).run before), phase result.2 = true)
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧
      binding.context.packet = packet ∧ (binding.root.word = Word.atom → phase after.1 = true) ∧
      ∃ leaf : S, (.ok (some handle), after.1) ∈ support
        ((service (.inl (.inr (.retain binding.accepted)))).run leaf) := by
  obtain ⟨binding, retained, returned, packetEq, leaf⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf service checks packet handle before after supported
  refine ⟨binding, retained, returned, packetEq, ?_, leaf⟩
  intro atom
  by_contra unused
  have emptyPhase : phase after.1 = false := by simpa only [Bool.not_eq_true] using unused
  let work := RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet
  obtain ⟨flag, called⟩ : ∃ flag,
      (.ok (some handle), (after, flag)) ∈ support
        ((simulateQ (wrapped service phase false) work).run (before, phase before.1)) := by
    have projected : (.ok (some handle), after) ∈ support
        (Prod.map id Prod.fst <$> (simulateQ (wrapped service phase false) work).run (before, phase before.1)) := by
      rw [RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.erase_program]
      exact supported
    obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ projected
    rcases actual with ⟨answer, finished, flag⟩
    change (.ok (some handle), after) = (answer, finished) at same
    cases same
    exact ⟨flag, called⟩
  have consistent := RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.program_consistent service phase preserved false
    work (before, phase before.1) (by rfl) (.ok (some handle), (after, flag)) called
  change flag = phase after.1 at consistent
  have flagFalse : flag = false := consistent.trans emptyPhase
  rw [flagFalse] at called
  have selected : some (.ok (some handle), (after, false)) ∈ support
      (mask <$> (simulateQ (wrapped service phase false) work).run (before, phase before.1)) := by
    rw [support_map]
    exact ⟨(.ok (some handle), (after, false)), called, rfl⟩
  have masked := RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.program_masked service phase marked work (before, phase before.1)
  have selectedLiteral := support_of_same masked _ selected
  obtain ⟨extended, literalCalled, sameMask⟩ := mem_support_map_peel _ _ selectedLiteral
  rcases extended with ⟨answer, finished, flag⟩
  cases flag with
  | true => cases sameMask
  | false =>
    change some (.ok (some handle), (after, false)) = some (answer, (finished, false)) at sameMask
    have sameResult := Option.some.inj sameMask
    cases sameResult
    have literalSupported : (.ok (some handle), after) ∈ support
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (literal service)) work).run before) := by
      have erased := RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.erase_program service phase true work (before, phase before.1)
      change Prod.map id Prod.fst <$> (simulateQ (wrapped service phase true) work).run (before, phase before.1) =
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (literal service)) work).run before at erased
      rw [← erased, support_map]
      exact ⟨(.ok (some handle), (after, false)), literalCalled, rfl⟩
    obtain ⟨literalBinding, literalHistory, _returned, _packetEq, literalWord, _leaf⟩ :=
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_literal (literal service) (fun _ => True)
        (RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.literal_law service) checks packet handle before after True.intro literalSupported
    have tail : [binding] = [literalBinding] := List.append_cancel_left (retained.symm.trans literalHistory)
    have equal : binding = literalBinding := (List.cons.inj tail).1
    rw [← equal] at literalWord
    exact literalWord atom

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open PqxdhKemIndCca
variable {I P : Type} {base : OracleSpec I}

/-- The exact actual full Current callback derives an atom binding's post-use phase internally, retaining the literal packet, actual native handle and supported retention leaf. No initial phase or caller source/no-atom policy is required. -/
theorem current_marked (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (handle : Nat)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧
      binding.context.packet = packet ∧ (binding.root.word = Word.atom → after.1.2.1.2.isSome) ∧
      ∃ leaf, (.ok (some handle), after.1) ∈ support
        ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate
          (.inl (.inr (.retain binding.accepted)))).run leaf) := by
  apply typedAccept_marked _ (fun before => before.2.1.2.isSome) _ _ checks packet handle before after supported
  · exact RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.current_getter setup selected pairs publicKey challenge candidate ambient
  · intro query before ready result called
    rw [RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_phase setup selected pairs publicKey challenge candidate
      ambient query before ready result called]
    exact ready

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention.typedAccept_marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention.typedAccept_marked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention.current_marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomRetention.current_marked
