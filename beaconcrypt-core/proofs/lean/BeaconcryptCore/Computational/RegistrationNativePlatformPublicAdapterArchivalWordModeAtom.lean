-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral
/-! Actual selected and ordinary callback modes preserve one shared Server atom-binding capacity. Ordinary mode genuinely encapsulates a literal Word and does not consume the selected getter; every local law is constructed from actual service bodies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent (symbolic)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw)
open RegistrationNativePlatformPublicAdapterArchivalWordAtomBound (Capacity)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev NativeState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)

/-- Ordinary mode runs the genuine encapsulation sampler, returns its literal Word and preserves the entire source state, including the selected getter phase. -/
theorem ordinary_getter (key : MlKem768PublicKey)
    (before : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (result : (MlKem768Ciphertext × Word) × NativeState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support
      ((symbolic setup ambient selected pairs publicKey challenge candidate false (.inr (.inl (.inl (.inr (.inr key)))))).run before)) :
    result.2 = before ∧ result.1.2 ≠ Word.atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    Bool.false_eq_true, ite_false, StateT.run_lift, bind_pure_comp, Functor.map_map] at supported
  obtain ⟨actual, _sampled, same⟩ := mem_support_map_peel _ _ supported
  change result = ((actual.1, Word.literal actual.2), before) at same
  cases same
  exact ⟨rfl, by intro impossible; cases impossible⟩

/-- Every ordinary-mode source query preserves an already-consumed selected getter, derived from the literal getter body or the unchanged actual service query. -/
theorem ordinary_phase
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK)) (ready : before.2.1.2.isSome)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × NativeState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((symbolic setup ambient selected pairs publicKey challenge candidate false query).run before)) :
    result.2.2.1.2 = before.2.1.2 := by
  rcases query with native | (((other | (pool | key)) | root) | hash)
  all_goals try (solve |
    rw [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_quiet setup ambient selected pairs publicKey challenge candidate false _ (by trivial)] at supported
    exact RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_phase setup selected pairs publicKey challenge candidate ambient _ before ready result supported)
  have same := (ordinary_getter setup ambient selected pairs publicKey challenge candidate key before result supported).1
  rw [same]

/-- The ordinary-mode service constructs its unconditional literal-getter law internally. No caller phase, pending-root or no-atom premise occurs. -/
theorem literal_law : LocalLaw (symbolic setup ambient selected pairs publicKey challenge candidate false) (fun _ => True) := by
  constructor
  · intro query before ready result supported
    exact True.intro
  · intro key before ready result supported
    exact (ordinary_getter setup ambient selected pairs publicKey challenge candidate key before result supported).2

/-- Either actual callback mode preserves the shared atom-binding capacity through every typed Accept Rust result. All source getter/phase laws are instantiated internally. -/
theorem accept_capacity (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (reply : RustM (Option Nat))
    (before after : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (symbolic setup ambient selected pairs publicKey challenge candidate exposed))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after := by
  cases exposed with
  | true =>
    rw [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected] at supported
    exact RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.current_accept setup ambient selected pairs publicKey challenge candidate
      checks packet reply before after bounded supported
  | false =>
    apply RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral.typedAccept_bound _ _
      (literal_law setup ambient selected pairs publicKey challenge candidate) _ checks packet reply before after bounded supported
    intro query current ready result called
    rw [ordinary_phase setup ambient selected pairs publicKey challenge candidate query current ready result called]
    exact ready

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.literal_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.literal_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.accept_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.accept_capacity
