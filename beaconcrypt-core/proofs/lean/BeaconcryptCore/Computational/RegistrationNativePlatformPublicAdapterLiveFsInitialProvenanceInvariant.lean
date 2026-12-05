-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenanceLowView
/-! The initial invariant retains the accepted joint observer invariant and origins for every token and root saved at the actual dispatch. All branch preservation laws keep the same full supported result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime StateH CellSpec cells wordH viewH)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack Layer)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

open PqxdhCorrelatedExtractFamily (Message)

/-- The saved dispatch keeps original source coordinates for its actual token view and root table. -/
def DispatchOriginsI (index : Nat) (log : List Message) (held : DispatchH RootO) : Prop :=
  (∀ token value, held.view.tokens token = some value → Origin index log value) ∧
    (∀ owner info, held.roots owner = some info → Origin index log info.root)

/-- The complete initial invariant retains original joint facts and the same captured dispatch origins. -/
def InitialInvOI (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before : ClientStateOI n source P KemSK) : Prop :=
  JointInvO hmac index (before.1.core, before.2) ∧
    ∀ held, before.1.selected = some held → DispatchOriginsI index (labelsH before.2.1.1.2.2) held

/-- Appending actual later receipts preserves every saved source coordinate. -/
theorem dispatchOriginsI_append (index : Nat) (past future : List Message) (held : DispatchH RootO)
    (prior : DispatchOriginsI index past held) : DispatchOriginsI index (past ++ future) held :=
  ⟨fun token value found => origin_append index past future value (prior.1 token value found),
    fun owner info found => origin_append index past future info.root (prior.2 owner info found)⟩

/-- A branch retaining its saved dispatch extends only the actual reached receipt carrier. -/
theorem initialInvOI_retained (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before after : ClientStateOI n source P KemSK) (prior : InitialInvOI hmac index before)
    (joint : JointInvO hmac index (after.1.core, after.2))
    (selected : after.1.selected = before.1.selected) (future : List Message)
    (grows : labelsH after.2.1.1.2.2 = labelsH before.2.1.1.2.2 ++ future) :
    InitialInvOI hmac index after := by
  refine ⟨joint, ?_⟩
  intro held found
  rw [grows]
  exact dispatchOriginsI_append index _ future held (prior.2 held (selected ▸ found))

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)


set_option backward.isDefEq.respectTransparency false in
/-- An actual ordinary initial call preserves the complete invariant on the same reached state. -/
theorem initial_ordinary_inv (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec).Domain)
    (before : ClientStateOI n source P KemSK) (prior : InitialInvOI cfg.setup.hmac index before)
    (result : (Combined).Range (.inl (.inl query)) × ClientStateOI n source P KemSK)
    (supported : result ∈ support ((initialObserver cfg index target bit (.inl (.inl query))).run before)) :
    InitialInvOI cfg.setup.hmac index result.2 := by
  rw [initialObserver, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map] at supported
  obtain ⟨actual, actualRun, rfl⟩ := supported
  change actual ∈ support ((simulateQ (wordO cfg index target)
    ((initialG lastO (some target.2.val) bit (.inl (.inl query))).run before.1)).run before.2) at actualRun
  erw [simulateQ_bind, StateT.run_bind] at actualRun
  obtain ⟨low, lowRun, finished⟩ := mem_support_bind_peel _ _ actualRun
  have eq := OracleComp.eq_of_mem_support_pure _ finished
  subst actual
  have lowSupported : (low.1.1, (low.1.2, low.2)) ∈ support
      ((stack (lowG lastO none) (wordO cfg index target) (.inl query)).run (before.1.core, before.2)) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map]
    exact ⟨low, lowRun, rfl⟩
  have joint := joint_low_inv cfg index target none (.inl query) (before.1.core, before.2) prior.1 _ lowSupported
  obtain ⟨future, grows⟩ := wordO_program_grow cfg index target _ before.2 prior.1.word low lowRun
  refine initialInvOI_retained cfg.setup.hmac index before _ prior ?_ ?_ (labelsH future) ?_
  · exact joint
  · rfl
  · simp only [labelsH, grows, List.filterMap_append]

set_option backward.isDefEq.respectTransparency false in
/-- An admitted initial Build captures the actual pre-call view and its existing source coordinates. -/
theorem initial_admitted_inv (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : ClientStateOI n source P KemSK) (prior : InitialInvOI cfg.setup.hmac index before)
    (allowed : !before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : (Combined).Range (.inl (.inr (.build session left right))) × ClientStateOI n source P KemSK)
    (supported : result ∈ support ((initialObserver cfg index target bit (.inl (.inr (.build session left right)))).run before)) :
    InitialInvOI cfg.setup.hmac index result.2 := by
  rw [initialObserver, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map] at supported
  obtain ⟨actual, actualRun, rfl⟩ := supported
  change actual ∈ support ((simulateQ (wordO cfg index target)
    ((initialG lastO (some target.2.val) bit (.inl (.inr (.build session left right)))).run before.1)).run before.2) at actualRun
  simp only [initialG, StateT.run, ite_eq_left allowed] at actualRun
  erw [simulateQ_bind] at actualRun
  change actual ∈ support (StateT.run _ before.2) at actualRun
  erw [StateT.run_bind] at actualRun
  obtain ⟨low, lowRun, finished⟩ := mem_support_bind_peel _ _ actualRun
  have eq := OracleComp.eq_of_mem_support_pure _ finished
  subst actual
  let query : Low.Domain := .inl (.inr (.build session (some (if bit then right else left))))
  have lowSupported : (low.1.1, (low.1.2, low.2)) ∈ support
      ((stack (A := fun q : Low.Domain => Low.Range q × View RootO)
        (lowViewG lastO none) (wordO cfg index target) query).run (before.1.core, before.2)) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map]
    exact ⟨low, lowRun, rfl⟩
  have joint := initial_joint_lowView_inv cfg index target none query _ prior.1 _ lowSupported
  obtain ⟨future, grows⟩ := wordO_program_grow cfg index target _ before.2 prior.1.word low lowRun
  refine ⟨joint, ?_⟩
  intro held found
  cases Option.some.inj found
  refine ⟨?_, ?_⟩
  · intro token value present
    exact initial_lowView_token_origin cfg index target none query _ prior.1.word _ lowSupported token value present
  · intro owner info present
    have origin := prior.1.origins.roots owner info present
    change Origin index (labelsH low.2.1.1.2.2) info.root
    rw [grows]
    simpa only [labelsH, List.filterMap_append] using origin_append index _ (labelsH future) info.root origin

set_option backward.isDefEq.respectTransparency false in
/-- A refused Build changes the original public bookkeeping and leaves all source origins intact. -/
theorem initial_refused_inv (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : ClientStateOI n source P KemSK) (prior : InitialInvOI cfg.setup.hmac index before)
    (denied : ¬(!before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right))
    (result : (Combined).Range (.inl (.inr (.build session left right))) × ClientStateOI n source P KemSK)
    (supported : result ∈ support ((initialObserver cfg index target bit (.inl (.inr (.build session left right)))).run before)) :
    InitialInvOI cfg.setup.hmac index result.2 := by
  rw [initialObserver, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map] at supported
  obtain ⟨actual, actualRun, rfl⟩ := supported
  change actual ∈ support ((simulateQ (wordO cfg index target)
    ((initialG lastO (some target.2.val) bit (.inl (.inr (.build session left right)))).run before.1)).run before.2) at actualRun
  simp only [initialG, StateT.run, ite_eq_right denied, simulateQ_pure] at actualRun
  have eq := OracleComp.eq_of_mem_support_pure _ actualRun
  subst actual
  refine ⟨⟨prior.1.word, ⟨prior.1.origins.roots, prior.1.origins.snapshots⟩,
    ⟨prior.1.kinds.roots, prior.1.kinds.snapshots⟩⟩, ?_⟩
  intro held found
  exact prior.2 held found

set_option backward.isDefEq.respectTransparency false in
/-- The explicit designation-transcript read preserves the SAME joint and saved-dispatch origins. -/
theorem initial_read_inv (bit : Bool)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : ClientStateOI n source P KemSK) (prior : InitialInvOI cfg.setup.hmac index before)
    (result : (Combined).Range (.inr request) × ClientStateOI n source P KemSK)
    (supported : result ∈ support ((initialObserver cfg index target bit (.inr request)).run before)) :
    InitialInvOI cfg.setup.hmac index result.2 := by
  rw [initialObserver, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map] at supported
  obtain ⟨actual, actualRun, rfl⟩ := supported
  change actual ∈ support ((simulateQ (wordO cfg index target)
    ((initialG lastO (some target.2.val) bit (.inr request)).run before.1)).run before.2) at actualRun
  erw [simulateQ_bind, StateT.run_bind] at actualRun
  obtain ⟨read, readRun, finished⟩ := mem_support_bind_peel _ _ actualRun
  have eq := OracleComp.eq_of_mem_support_pure _ finished
  subst actual
  let transcript := RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.1.transcript
  have readSupported : (read.1.1, (read.1.2, read.2)) ∈ support
      ((stack (readT transcript (some target.2.val)) (wordO cfg index target) request).run (before.1.core, before.2)) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, support_map]
    exact ⟨read, readRun, rfl⟩
  have joint := initial_joint_read_inv cfg index target transcript (some target.2.val) request _ prior.1 _ readSupported
  obtain ⟨future, grows⟩ := wordO_program_grow cfg index target _ before.2 prior.1.word read readRun
  refine initialInvOI_retained cfg.setup.hmac index before _ prior ?_ ?_ (labelsH future) ?_
  · exact joint
  · rfl
  · simp only [labelsH, grows, List.filterMap_append]

/-- Every original initial query preserves the full joint and captured-token invariant. -/
theorem initial_query_inv (bit : Bool) (query : (Combined).Domain)
    (before : ClientStateOI n source P KemSK) (prior : InitialInvOI cfg.setup.hmac index before)
    (result : (Combined).Range query × ClientStateOI n source P KemSK)
    (supported : result ∈ support ((initialObserver cfg index target bit query).run before)) :
    InitialInvOI cfg.setup.hmac index result.2 := by
  rcases query with (ordinary | challenge) | request
  · exact initial_ordinary_inv cfg index target bit ordinary before prior result supported
  · cases challenge with
    | build session left right =>
      by_cases allowed : !before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
      · exact initial_admitted_inv cfg index target bit session left right before prior allowed result supported
      · exact initial_refused_inv cfg index target bit session left right before prior allowed result supported
  · exact initial_read_inv cfg index target bit request before prior result supported

/-- The SAME adaptive initial observer run retains all joint facts and captured source coordinates. -/
theorem initial_program_inv (bit : Bool) {Value : Type} (work : OracleComp Combined Value)
    (before : ClientStateOI n source P KemSK) (prior : InitialInvOI cfg.setup.hmac index before)
    (result : Value × ClientStateOI n source P KemSK)
    (supported : result ∈ support ((simulateQ (initialObserver cfg index target bit) work).run before)) :
    InitialInvOI cfg.setup.hmac index result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    change result ∈ support (pure (value, before)) at supported
    have eq := OracleComp.eq_of_mem_support_pure _ supported
    subst result
    exact prior
  | query_bind query continuation ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
    obtain ⟨middle, first, remaining⟩ := mem_support_bind_peel _ _ supported
    exact ih middle.1 middle.2
      (initial_query_inv cfg index target bit query before prior middle first) remaining

#guard_full_output_values dispatchOriginsI_append includes [origin_append]
#guard_full_output_values initialInvOI_retained includes [dispatchOriginsI_append]
#guard_full_output_values initial_ordinary_inv includes [joint_low_inv, wordO_program_grow, initialInvOI_retained]
#guard_full_output_values initial_admitted_inv includes [initial_joint_lowView_inv, initial_lowView_token_origin, wordO_program_grow]
#guard_full_output_values initial_refused_inv includes [OracleComp.eq_of_mem_support_pure]
#guard_full_output_values initial_read_inv includes [initial_joint_read_inv, initialInvOI_retained, wordO_program_grow]
#guard_full_output_values initial_query_inv includes [initial_ordinary_inv, initial_admitted_inv, initial_refused_inv, initial_read_inv]
#guard_full_output_values initial_program_inv includes [initial_query_inv, OracleComp.inductionOn]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.DispatchOriginsI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.DispatchOriginsI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.InitialInvOI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.InitialInvOI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.dispatchOriginsI_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.dispatchOriginsI_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialInvOI_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialInvOI_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_ordinary_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_ordinary_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_admitted_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_admitted_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_refused_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_refused_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_read_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_read_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_program_inv
