-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf
/-! The root-reference agreement driver of the Accept stage under the memo handler and under the Codex interpreter.

On the memo side the driver presence leaf answers from the private root memo with the uniform root leaf, and every other agreement query runs the concrete tail interpreter `EntryCallbacksAccept.agreementTail` (`ArchivalRootReferenceDriverMemo.handler`). On the Codex side every driver query runs the Word server agreement (`ArchivalWordServerInterface.agreement`: request log, then the Word primitive routing) in the changed-root model over the concrete ambient. `ArchivalRootReferenceDriverMemoSource.program_ast_source` and `ArchivalRootReferenceRetain.driver_source` reduce both to the same root-tracked agreement program over the agreement specification, interpreted by `ArchivalRootReferenceDriverMemoSource.original` respectively by the Codex agreement interpreter `agreementWord`.

`old_step` couples these two agreement interpreters query by query, for root and non-root agreement queries alike, with the Codex state rendered from a fixed root map (`render`): the uniform root leaf is the same on both sides; conversion, generation and DH go to the Server role backend, encapsulation to the early KEM provider or to the literal KEM, and the request log is extended identically. `old_program` lifts this to whole agreement programs. `drive_step` is the resulting coupling of a whole allowed driver program (in particular the bounded Server admission driver): its premise is the memo validity and the token-store reference coverage, which make every live token's restored root value stable under the memo updates of the run (`ArchivalRootReferenceDriverMemo.program`, `ArchivalRootReferenceStoreMemo.restore`). No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute (erase Commutes)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf (MemoState CodexState FlatState maskTail word codex
  codexMasked flatErase)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (function : A → B) (work : StateT S m A)
    (before : S) : (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m] (work : StateT S m A) (next : A → StateT S m B)
    (before : S) : (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  change work >>= (fun value => pure (value, before)) = _
  rw [bind_pure_comp]

private theorem map_congr_support {α β : Type} (work : ProbComp α) {first second : α → β}
    (same : ∀ value ∈ support work, first value = second value) : first <$> work = second <$> work := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support work fun value supported => by rw [Function.comp_apply, same value supported]; rfl

/-- The agreement-level memo state: the root cache, the token store and the tail. -/
abbrev OldState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  RootOracle.QueryCache × (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State Unit × Tail n mlSource KemSK P)

/-- The Codex state an agreement-level memo state stands for, with the native tokens restored at a fixed root map. -/
def render (roots : Roots) (state : OldState n mlSource KemSK P) : CodexState n mlSource KemSK P :=
  (word roots state.2.1 (maskTail state.2.2), state.1)

private theorem retain_compose (checks : PqxdhServerAuthExperiment.Checks) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks
      ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source checks := by
  funext query previous
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source]

section Concrete
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (candidate : MlKemSharedSecret) (exposed : Bool)

local notation "SERVICE" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed
local notation "FLAT" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.flat setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed
local notation "TAIL" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail (n := n) (mlSource := mlSource)
  (P := P) setup checks representation created.seed selected pairs publicKey challenge exposed

/-- The Codex agreement interpreter: the Word server agreement in the changed-root model. -/
noncomputable def agreementWord : QueryImpl Old (StateT (CodexState n mlSource KemSK P) ProbComp) := fun query =>
  simulateQ SERVICE (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)

/-- The memo agreement interpreter: the uniform root leaf on the root cache, the tail agreement interpreter otherwise. -/
noncomputable def agreementMemo : QueryImpl Old (StateT (OldState n mlSource KemSK P) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original setup.hmac
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := Unit) TAIL)

local notation "WORD" => agreementWord (n := n) (mlSource := mlSource) (P := P) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
  credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed
local notation "MEMOOLD" => agreementMemo setup checks representation created selected pairs publicKey challenge exposed

/-- One agreement query of the memo interpreter is one agreement query of the Codex interpreter, after rendering at a fixed root map and erasing the Word root history. -/
theorem old_step (roots : Roots) (query : Old.Domain) (before : OldState n mlSource KemSK P) :
    Prod.map id (render roots) <$> (MEMOOLD query).run before =
      Prod.map id erase <$> (WORD query).run (render roots before) := by
  rcases before with ⟨cache, store, tail⟩
  rcases query with ⟨request, marker⟩
  cases request
  case root request =>
    simp only [agreementMemo, agreementWord, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, RegistrationWorldAgreement.recorded, List.append_nil,
      QueryImpl.compose, simulateQ_bind, simulateQ_spec_query, StateT.run,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
      RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativeKemServerInterface.other, bind_apply, map_pure, pure_bind, Functor.map_map]
    rfl
  all_goals cases exposed
  all_goals simp only [agreementMemo, agreementWord, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate, RegistrationWorldAgreement.recorded,
      QueryImpl.compose, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run, bind_apply, pure_apply,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
      RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,




      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativeKemServerInterface.other, map_pure, pure_bind, Functor.map_map]
  all_goals try rfl
  all_goals rename_i key
  all_goals cases key
  all_goals simp only [












      simulateQ_pure,
      pure_apply,











      map_pure]
  all_goals try rfl
  all_goals split_ifs
  all_goals simp only [


      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail,





      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,



      simulateQ_spec_query, simulateQ_map, simulateQ_pure,
      StateT.run, map_apply, pure_apply, lift_apply,

      RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,



      map_pure, Functor.map_map, Bool.false_eq_true, ite_true, ite_false]
  all_goals rfl

/-- The Codex agreement interpreter commutes with erasing the Word root history. -/
theorem agreementWord_commutes (query : Old.Domain) : Commutes erase (WORD query) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.program_commutes (n := n) (source := mlSource)
    (E := E) (P := P) setup
    (RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root setup.hmac) exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)

/-- Whole agreement programs of the memo interpreter are agreement programs of the Codex interpreter, after rendering at a fixed root map and erasing the Word root history. -/
theorem old_program {β : Type} (roots : Roots) (work : OracleComp Old β) (before : OldState n mlSource KemSK P) :
    Prod.map id (render roots) <$> (simulateQ MEMOOLD work).run before =
      Prod.map id erase <$> (simulateQ WORD work).run (render roots before) := by
  let normalized : QueryImpl Old (StateT (CodexState n mlSource KemSK P) ProbComp) := fun query state =>
    Prod.map id erase <$> (WORD query).run state
  have left := OracleComp.map_run_simulateQ_eq_of_query_map_eq MEMOOLD normalized (render roots)
    (fun query state => old_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed roots query state) work before
  have right := OracleComp.map_run_simulateQ_eq_of_query_map_eq WORD normalized erase
    (fun query state => agreementWord_commutes setup checks representation created selected pairs publicKey challenge wire route
      reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper candidate exposed query state)
    work (render roots before)
  rw [left, right]
  rfl

/-- One flattened Codex program runs the Word interpretation of the root-reference source program. -/
theorem flat_program {α : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec α)
    (before : FlatState n mlSource KemSK P) :
    (simulateQ FLAT work).run before = (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ SERVICE ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source (n := n)
        (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) work).run before.1)).run before.2 := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  simp only [Prod.mk.eta]
  rw [id_map']
  rfl

omit primitive in
private theorem store_kept {α : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (before : MemoState n mlSource KemSK P) (result : α × MemoState n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := Unit) TAIL)) work).run before)) :
    result.2.2.1 = before.2.1 := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current => current.2.1 = before.2.1) ?_ work before rfl result supported
  intro query current prior actual called
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run, support_map] at called
    obtain ⟨reply, _queried, same⟩ := called
    cases same
    exact prior
  | inr selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive, StateT.run, Functor.map_map, support_map] at called
    obtain ⟨reply, _queried, same⟩ := called
    cases same
    exact prior

/-- A whole allowed root-reference driver program (for instance the bounded Server admission driver) under the memo handler and under the Codex interpreter: equal replies and the masked rendering of the memo poststate is the history-erased Codex poststate. The premises are the memo validity and the token-store reference coverage. -/
theorem drive_step {α : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed)
    (before : MemoState n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid setup.hmac before.1)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1 before.2.1) :
    Prod.map id codexMasked <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := Unit) TAIL)) work).run before =
      Prod.map id flatErase <$> (simulateQ FLAT (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work))).run (codexMasked before) := by
  have ast := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_ast_source setup.hmac
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := Unit) TAIL) work allowed before
  have old := old_program setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
    view failure allocation reserveRegistration reservePeer erased helper candidate exposed before.1.roots
    ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run before.1.roots) (before.1.cache, before.2)
  have stable : ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := Unit) TAIL)) work).run before),
      Prod.map id codexMasked result =
        (fun current => (current.1, (current.2.1.roots, render before.1.roots (current.2.1.cache, current.2.2)))) result := by
    intro result supported
    have kept := store_kept setup checks representation created selected pairs publicKey challenge exposed work before result supported
    have roots := (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program setup.hmac _ work before result valid
      supported).2
    have restored := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore before.1 result.2.1
      (fun _ : Unit => (maskTail result.2.2.2).world) result.2.2.1 (kept ▸ referenced) (fun key recorded => (roots key recorded).2)
    simp only [Prod.map, id_eq, codexMasked, render, word, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore, restored]
  rw [map_congr_support (first := Prod.map id codexMasked) _ stable, flat_program, ← QueryImpl.simulateQ_compose, retain_compose checks,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driver_source, ← QueryImpl.simulateQ_compose]
  have word_compose : (SERVICE ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks) = WORD := rfl
  rw [word_compose]
  have mapped := congrArg (fun run => (fun result => (result.1.1, (result.1.2, result.2))) <$> run) old
  simp only [Functor.map_map, Prod.map, id_eq] at mapped
  have flatMapped : Prod.map id flatErase <$> ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ WORD ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run
        (codexMasked before).1)).run (codexMasked before).2) =
      (fun result => (result.1.1, (result.1.2, render before.1.roots result.2))) <$>
        (simulateQ MEMOOLD ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run
          before.1.roots)).run (before.1.cache, before.2) := by
    simp only [Functor.map_map, Prod.map, id_eq, flatErase]
    exact mapped.symm
  rw [flatMapped]
  simp only [agreementMemo]
  rw [← ast, Functor.map_map]

end Concrete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.OldState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.OldState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.agreementWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.agreementWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.agreementMemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.agreementMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.old_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.old_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.agreementWord_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.agreementWord_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.old_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.old_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.flat_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.flat_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.drive_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.drive_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver
