-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad
/-! Literalizing only exposed getter reply Words changes no execution before actual getter consumption. The same source poststate, full private receipt coordinate and monotone phase mask are retained; no probability or crypto loss is introduced by this local safety comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Full (S : Type) := (S × State) × Bool

def literalWord : Word := .literal ⟨List.replicate 32 0, by simp⟩

def reply (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query →
      (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query := match query with
  | .inr (.inl (.inl (.inr (.inr _)))) => fun actual => (actual.1, literalWord)
  | _ => id

noncomputable def literal
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp) := fun query before =>
  Prod.map (reply query) id <$> (service query).run before

def stamp (phase : S → Bool) (before : Full S) {B : Type} (actual : B × (S × State)) : B × Full S :=
  (actual.1, (actual.2, before.2 || phase actual.2.1))

noncomputable def wrapped
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (phase : S → Bool) (literalized : Bool) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (Full S) ProbComp) := fun query before =>
  stamp phase before <$> (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
    (if literalized then literal service else service) query).run before.1

variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (phase : S → Bool)
    (marked : ∀ key before, ∀ result ∈ support
      ((service (.inr (.inl (.inl (.inr (.inr key)))))).run before), phase result.2 = true)

include marked in
private theorem query_masked
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : Full S) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask <$> (wrapped service phase false query).run before =ᵈ
      RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask <$> (wrapped service phase true query).run before := by
  rcases query with ambient | (((other | (pool | key)) | root) | hash)
  all_goals simp only [wrapped, Bool.false_eq_true, ite_false, ite_true, literal,
    RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation,
    StateT.run, Functor.map_map, reply, Prod.map, id_eq]
  all_goals try exact EvalDistEq.rfl
  simp only [map_eq_bind_pure_comp]
  apply OracleComp.EvalDistEq.bind_congr_of_support
    ((service (.inr (.inl (.inl (.inr (.inr key)))))).run before.1.1)
  intro actual supported
  have consumed := marked key before.1.1 actual supported
  simp only [Function.comp_apply, stamp, RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask,
    consumed, Bool.or_true, ite_true]
  exact EvalDistEq.rfl

private theorem absorbing (literalized : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Absorbing (wrapped service phase literalized) := by
  intro query before flagged result supported
  obtain ⟨actual, _called, same⟩ := mem_support_map_peel _ _ supported
  simp only [same, stamp, flagged, Bool.true_or]

include marked in
/-- The complete actual adaptive Word program and its literalized-getter program have exactly the same full masked source distribution. -/
theorem program_masked (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A) (before : Full S) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask <$>
      (simulateQ (wrapped service phase false) work).run before =ᵈ
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask <$>
      (simulateQ (wrapped service phase true) work).run before :=
  RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_masked _ _
    (fun query current _good => query_masked service phase marked query current)
    (absorbing service phase false) (absorbing service phase true) work before

private theorem erase_query (literalized : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : Full S) :
    Prod.map id Prod.fst <$> (wrapped service phase literalized query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (if literalized then literal service else service) query).run before.1 := by
  simp only [wrapped, StateT.run, Functor.map_map, stamp, Prod.map, id_eq]
  exact id_map _

/-- Erasing only the monotone phase flag recovers every full actual or literalized receipt/native execution, including all adaptive outcomes. -/
theorem erase_program (literalized : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A) (before : Full S) :
    Prod.map id Prod.fst <$> (simulateQ (wrapped service phase literalized) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (if literalized then literal service else service)) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (erase_query service phase literalized) work before

/-- The literalized source itself constructs the unconditional local no-atom laws; no source reply policy is assumed. -/
theorem literal_law : RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.LocalLaw (literal service) (fun _ => True) := by
  constructor
  · intro query before _ready result _supported
    exact True.intro
  · intro key before _ready result supported
    simp only [literal, reply, StateT.run, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    intro impossible
    cases impossible

private theorem native_support (literalized : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : Full S)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × Full S)
    (supported : result ∈ support ((wrapped service phase literalized query).run before)) :
    ∃ actual, (actual, result.2.1.1) ∈ support ((service query).run before.1.1) := by
  cases literalized <;>
    simp only [wrapped, Bool.false_eq_true, ite_false, ite_true, literal,
      RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation,
      StateT.run, Functor.map_map, support_map] at supported
  all_goals obtain ⟨actual, called, same⟩ := supported
  all_goals cases same
  all_goals exact ⟨actual.1, called⟩

def Consistent (phase : S → Bool) (before : Full S) : Prop := before.2 = phase before.1.1

variable (preserved : ∀ query before, phase before = true → ∀ result ∈ support ((service query).run before), phase result.2 = true)

include preserved in
private theorem query_consistent (literalized : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : Full S)
    (consistent : Consistent phase before)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × Full S)
    (supported : result ∈ support ((wrapped service phase literalized query).run before)) :
    Consistent phase result.2 := by
  obtain ⟨actualReply, called⟩ := native_support service phase literalized query before result supported
  obtain ⟨actual, _called, same⟩ := mem_support_map_peel _ _ supported
  have stamped : result.2.2 = (before.2 || phase result.2.1.1) := by simp only [same, stamp]
  change result.2.2 = phase result.2.1.1
  rw [stamped, consistent]
  cases incoming : phase before.1.1 with
  | false => rfl
  | true =>
    have later := preserved query before.1.1 incoming (actualReply, result.2.1.1) called
    rw [later]
    rfl

include preserved in
/-- A phase flag initialized from the actual source phase equals that source phase after every supported complete continuation. -/
theorem program_consistent (literalized : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : Full S) (consistent : Consistent phase before) (result : A × Full S)
    (supported : result ∈ support ((simulateQ (wrapped service phase literalized) work).run before)) :
    Consistent phase result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (wrapped service phase literalized) (Consistent phase)
    (query_consistent service phase preserved literalized) work before consistent result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.program_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.program_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.erase_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.erase_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.literal_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.literal_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.program_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomMask.program_consistent
