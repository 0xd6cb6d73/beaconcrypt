-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet
/-! Actual selected/ordinary callback modes preserve one shared retained Server atom-origin capacity through every callback result. The invariant is about concrete original Word/token occurrences, and implies no input/root/material injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent (symbolic)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw)
open RegistrationNativePlatformPublicAdapterArchivalWordAtomBound (Capacity)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet (NonAccept)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev NativeState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)

/-- Both actual callback modes construct their phase-preservation and late literal-getter laws internally. -/
theorem phase_law : LocalLaw (symbolic setup ambient selected pairs publicKey challenge candidate exposed)
    (fun before => before.2.1.2.isSome) := by
  cases exposed with
  | true =>
    rw [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected]
    exact RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.concrete_law setup ambient selected pairs publicKey challenge candidate
  | false =>
    constructor
    · intro query before ready result supported
      rw [RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_phase setup ambient selected pairs publicKey challenge candidate query before ready result supported]
      exact ready
    · intro key before _ result supported
      exact (RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_getter setup ambient selected pairs publicKey challenge candidate key before result supported).2

private theorem quiet_capacity (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (quiet : NonAccept query)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (before after : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (symbolic setup ambient selected pairs publicKey challenge candidate exposed))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after :=
  RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_no_retain_bound _ _
    (phase_law setup ambient selected pairs publicKey challenge candidate exposed) _
    (RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_retain setup checks wire query quiet)
    before after reply bounded supported


/-- Every actual typed callback, including Accept failure/refusal/divergence and corrected Finish, preserves the one-origin capacity in either selected/ordinary mode. -/
theorem query_capacity (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (before after : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (symbolic setup ambient selected pairs publicKey challenge candidate exposed))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after := by
  by_cases quiet : NonAccept query
  · exact quiet_capacity setup ambient selected pairs publicKey challenge candidate exposed checks wire query quiet reply before after bounded supported
  · rcases query with coin | command
    · exact False.elim (quiet trivial)
    · cases command with
      | accept packet => exact RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.accept_capacity setup ambient selected pairs publicKey challenge candidate exposed checks packet reply before after bounded supported
      | _ => exact False.elim (quiet trivial)

/-- Arbitrary adaptive actual typed callback sequences preserve the same concrete retained occurrence capacity with all native/provider effects and private receipts. -/
theorem program_capacity (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (reply : Value)
    (before after : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (symbolic setup ambient selected pairs publicKey challenge candidate exposed))
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire) work)).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after := by
  rw [← QueryImpl.simulateQ_compose] at supported
  apply OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current => Capacity (fun state => state.2.1.2.isSome) current)
    _ work before bounded (reply, after) supported
  intro query current prior result called
  exact query_capacity setup ambient selected pairs publicKey challenge candidate exposed checks wire query result.1 current result.2 prior called

/-- The actual raw low parser and Slice/native adapter preserve occurrence capacity without any successful-parse or accepted-session premise. -/
theorem low_capacity (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (before after : NativeState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (symbolic setup ambient selected pairs publicKey challenge candidate exposed))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after :=
  program_capacity setup ambient selected pairs publicKey challenge candidate exposed checks RegistrationNativeConcreteCodec.wire _ reply before after bounded supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.phase_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.phase_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.query_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.query_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.program_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.program_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.low_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.low_capacity

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity
