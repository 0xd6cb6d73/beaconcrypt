-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector
/-! Retained-origin capacity is insensitive to the actual root reply or its separate private cache. This executable source model changes only the root leaf, preserving the literal native/Current/provider callbacks and original request history. It will be instantiated by the consistent uniform-root interpreter, rather than transporting an invariant across a cryptographic hop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK E P Cache Value : Type} {base : OracleSpec I}
abbrev RootSpec := (agreement.RootKdfRequest × Word) →ₒ core.option.Option (Array Std.U8 32#usize)
abbrev State := TraceState (n := n) (source := source) (P := P) (KemSK := KemSK) × Cache

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (candidate : MlKemSharedSecret)
variable (root : QueryImpl RootSpec (StateT Cache ProbComp))

noncomputable def service (exposed : Bool) : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp)
  | .inr (.inl (.inr request)) => fun before =>
      (fun result => (result.1, ((before.1.1, (before.1.2.1,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace (before.1.1, before.1.2.1) (.inr request) result.1 before.1.2.2)), result.2))) <$>
        (root request).run before.2
  | query => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed query).run before.1

/-- Arbitrary root replies and root-cache effects preserve the actual selected getter phase and late literal-getter law. -/
theorem phase_law (exposed : Bool) : LocalLaw
    (service setup ambient selected pairs publicKey challenge candidate root exposed)
    (fun before => before.1.2.1.2.isSome) := by
  have old := RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.phase_law setup ambient selected pairs publicKey challenge candidate exposed
  constructor
  · intro query before ready result supported
    rcases query with ambientQuery | ((primitive | request) | publicQuery)
    · simp only [service, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact old.preserved _ before.1 ready actual called
    · simp only [service, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact old.preserved _ before.1 ready actual called
    · simp only [service, StateT.run, support_map] at supported
      obtain ⟨actual, _called, same⟩ := supported
      cases same
      exact ready
    · simp only [service, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact old.preserved _ before.1 ready actual called
  · intro key before ready result supported
    simp only [service, StateT.run, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact old.getter key before.1 ready actual called

/-- The selected getter marks its actual first-use phase independently of every root reply and private root cache. -/
theorem getter_marked (key : MlKem768PublicKey)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (result : (MlKem768Ciphertext × Word) × State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (supported : result ∈ support ((service setup ambient selected pairs publicKey challenge candidate root true
      (.inr (.inl (.inl (.inr (.inr key)))))).run before)) : result.2.1.2.1.2.isSome := by
  simp only [service, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  rw [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_selected] at called
  exact RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.current_getter setup selected pairs publicKey challenge candidate ambient key before.1 actual called

/-- Ordinary getters stay literal even when the root interpreter and its private cache are changed. -/
theorem ordinary_law : LocalLaw (service setup ambient selected pairs publicKey challenge candidate root false) (fun _ => True) := by
  constructor
  · intro _ _ _ _ _
    trivial
  · intro key before _ result supported
    simp only [service, StateT.run, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact (RegistrationNativePlatformPublicAdapterArchivalWordModeAtom.ordinary_getter setup ambient selected pairs publicKey challenge candidate
      key before.1 actual called).2

/-- The literal complete Server Accept preserves one retained atom-origin capacity in either callback mode under every root reply, without assuming a successful root or supplied controller invariant. -/
theorem accept_capacity (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (reply : RustM (Option Nat))
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (service setup ambient selected pairs publicKey challenge candidate root exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) after := by
  cases exposed with
  | true =>
    exact RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.typedAccept_bound _ _
      (phase_law setup ambient selected pairs publicKey challenge candidate root true)
      (getter_marked setup ambient selected pairs publicKey challenge candidate root) checks packet reply before after prior supported
  | false =>
    exact RegistrationNativePlatformPublicAdapterArchivalWordAtomBoundLiteral.typedAccept_bound _ _
      (ordinary_law setup ambient selected pairs publicKey challenge candidate root)
      (phase_law setup ambient selected pairs publicKey challenge candidate root false).preserved
      checks packet reply before after prior supported

/-- Every literal typed callback preserves the same capacity under arbitrary root replies; non-Accept zero-retain certificates come from the actual corrected callback AST. -/
theorem typed_capacity (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (service setup ambient selected pairs publicKey challenge candidate root exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) after := by
  by_cases quiet : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept query
  · exact RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_no_retain_bound _ _
      (phase_law setup ambient selected pairs publicKey challenge candidate root exposed) _
      (RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_retain setup checks wire query quiet)
      before after reply prior supported
  · rcases query with coin | command
    · exact False.elim (quiet trivial)
    · cases command with
      | accept packet => exact accept_capacity setup ambient selected pairs publicKey challenge candidate root exposed checks packet reply before after prior supported
      | _ => exact False.elim (quiet trivial)

/-- Adaptive typed programs preserve occurrence capacity in the changed-root experiment directly, with all actual native/provider effects and private root-cache state. -/
theorem program_capacity (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (reply : Value)
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (service setup ambient selected pairs publicKey challenge candidate root exposed))
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire) work)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) after := by
  rw [← QueryImpl.simulateQ_compose] at supported
  apply OracleComp.simulateQ_run_preserves_inv_of_query _
    (fun current => RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun state => state.1.2.1.2.isSome) current)
    _ work before prior (reply, after) supported
  intro query current ready result called
  exact typed_capacity setup ambient selected pairs publicKey challenge candidate root exposed checks wire query result.1 current result.2 ready called

/-- The actual low parser and Slice admission preserve capacity under the changed-root interpreter on every parse, refusal, failure and divergence path. -/
theorem low_capacity (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (service setup ambient selected pairs publicKey challenge candidate root exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.Capacity (fun current => current.1.2.1.2.isSome) after :=
  program_capacity setup ambient selected pairs publicKey challenge candidate root exposed checks RegistrationNativeConcreteCodec.wire
    _ reply before after prior supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.phase_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.phase_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.getter_marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.getter_marked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.ordinary_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.ordinary_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.accept_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.accept_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.typed_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.typed_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.program_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.program_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.low_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.low_capacity

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
