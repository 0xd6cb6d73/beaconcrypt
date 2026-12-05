-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBound
/-! A genuine literal encapsulation mode cannot append an atom-root token, regardless of the selected getter phase. Every actual Accept outcome preserves the count, and local phase monotonicity then preserves the shared capacity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention (atoms)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw)
open RegistrationNativePlatformPublicAdapterArchivalWordAtomBound (Capacity)
variable {n : Nat} {KemSK E S : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))

/-- An unconditional literal-getter source law preserves the atom-binding count through the complete actual typed Accept, including refusal, Rust failure and divergence. -/
theorem typedAccept_atoms (law : LocalLaw service (fun _ => True))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (reply : RustM (Option Nat))
    (before after : S × State)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    atoms after.2 = atoms before.2 := by
  rcases RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_shape service checks packet reply before after supported with
    unchanged | ⟨binding, _history, returned⟩
  · simp only [atoms, unchanged]
  · rw [returned] at supported
    exact RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_atoms service (fun _ => True) law
      checks packet binding.handle before after True.intro supported

/-- Ordinary-mode literal getters do not need to consume the selected getter. Their actual per-query phase monotonicity and literal replies preserve the same shared atom capacity on every Accept outcome. -/
theorem typedAccept_bound (phase : S → Bool) (law : LocalLaw service (fun _ => True))
    (monotone : ∀ query before, phase before = true → ∀ result ∈ support ((service query).run before), phase result.2 = true)
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (reply : RustM (Option Nat))
    (before after : S × State) (bounded : Capacity phase before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    Capacity phase after := by
  have same := typedAccept_atoms service law checks packet reply before after supported
  cases initial : phase before.1 with
  | false =>
    have zero : atoms before.2 = 0 := Nat.eq_zero_of_le_zero (by simpa only [Capacity, initial, Bool.false_eq_true, ite_false] using bounded)
    simp only [Capacity, same, zero, Nat.zero_le]
  | true =>
    have phaseLaw : LocalLaw service (fun current => phase current = true) :=
      ⟨monotone, fun key current _ result called => law.getter key current True.intro result called⟩
    have finalPhase := RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_phase service phase phaseLaw
      _ before initial (reply, after) supported
    simpa only [Capacity, same, finalPhase, initial, ite_true] using bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral.typedAccept_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral.typedAccept_atoms

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral.typedAccept_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral.typedAccept_bound
