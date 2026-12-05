-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop

/-! The canonical initial client obeys the accepted slot-client discipline. Its initial decision and candidate list are pure functions of the final reply and client state, definitionally equal to the original initial event components. Ordinary and challenge callbacks issue only view and low queries, and the only read is the designation-prefix read followed by the literal read continuation on the client core. Every query keeps all earlier disclosures and the sticky flag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG Low lowG afterLowG readK ReadReply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (ClientExtends low_extends)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG lowViewG eligibleH eligibleCorrectH
  witnessH capturedRoot okI candsI IPoint)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (designationPrefix)
open CtxRomAuth
variable {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-! ### Pure initial event components on the upper result -/

open Classical in
/-- The original initial decision read on the reply and initial client state only: sticky flag clear, original eligibility or correctness, selected session and captured root handle. -/
noncomputable def initialOk (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (result : Value × StateGI CellService.Handle source KemSK) : Bool :=
  !result.2.core.flag &&
    (if winning then eligibleCorrectH crypto canonical budget guess bit result.1 result.2
      else eligibleH crypto canonical budget result.2) &&
    decide (∃ held, witnessH crypto canonical budget result.2 = some held ∧ held.session = target) &&
    decide (capturedRoot result.2 = some .root)
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialOk

/-- Every chronologically disclosed value of the final core history, including every root-input block, is a candidate. -/
noncomputable def initialCandsU (result : Value × StateGI CellService.Handle source KemSK) : List CtxKey :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] result.2.core.history).map
    RawCtxSelectedQueryTrace.rootVector
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCandsU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCandsU

/-- The pure decision is definitionally the original initial decision, which never reads the Word state. -/
theorem okI_native {n : Nat} {P : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (point : IPoint n source P KemSK Value) :
    okI crypto canonical budget target winning guess bit point =
      initialOk crypto budget target winning guess bit (point.1, point.2.1) := rfl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.okI_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.okI_native

/-- The pure candidate list is definitionally the original initial candidate list. -/
theorem candsI_native {n : Nat} {P : Type} (point : IPoint n source P KemSK Value) :
    candsI point = initialCandsU (point.1, point.2.1) := rfl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.candsI_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.candsI_native

/-! ### Local read syntax and core extension of the lower callbacks -/

section Lower
variable {Root ObsT : Type}

/-- One low callback issues exactly one view and one low query, never a read. -/
theorem lowG_nonread (lastOf : ObsT → Option Root) (scope : Option Scope) (query : Low.Domain)
    (before : StateG Root source KemSK) :
    AllQueriesSatisfy ((lowG lastOf scope query).run before) ClientReadSyntax.Nonread := by
  change AllQueriesSatisfy (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun view =>
    OracleComp.queryBind (.low view.parsed query) (fun result =>
      pure (result.1, afterLowG lastOf scope query result.1 result.2 view before)))) ClientReadSyntax.Nonread
  exact ⟨True.intro, fun _ => ⟨True.intro, fun _ => True.intro⟩⟩
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowG_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowG_nonread

/-- The view-returning challenge callback issues the same two nonread queries. -/
theorem lowViewG_nonread (lastOf : ObsT → Option Root) (scope : Option Scope) (query : Low.Domain)
    (before : StateG Root source KemSK) :
    AllQueriesSatisfy ((lowViewG lastOf scope query).run before) ClientReadSyntax.Nonread := by
  change AllQueriesSatisfy (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun view =>
    OracleComp.queryBind (.low view.parsed query) (fun result =>
      pure ((result.1, view), afterLowG lastOf scope query result.1 result.2 view before)))) ClientReadSyntax.Nonread
  exact ⟨True.intro, fun _ => ⟨True.intro, fun _ => True.intro⟩⟩
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowViewG_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowViewG_nonread

/-- Every supported low callback result extends the core. -/
theorem lowG_extends (lastOf : ObsT → Option Root) (scope : Option Scope) (query : Low.Domain)
    (before : StateG Root source KemSK) (result : Low.Range query × StateG Root source KemSK)
    (supported : result ∈ support ((lowG lastOf scope query).run before)) :
    ClientExtends before result.2 := by
  change result ∈ support (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun view =>
    OracleComp.queryBind (.low view.parsed query) (fun reply =>
      pure (reply.1, afterLowG lastOf scope query reply.1 reply.2 view before)))) at supported
  obtain ⟨view, suffix⟩ := PFunctor.FreeM.mem_support_liftBind.mp supported
  obtain ⟨reply, returned⟩ := PFunctor.FreeM.mem_support_liftBind.mp suffix
  have same := eq_of_mem_support_pure _ returned
  subst result
  exact low_extends lastOf scope query reply.1 reply.2 view before
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowG_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowG_extends

/-- Every supported view-returning challenge callback result extends the core. -/
theorem lowViewG_extends (lastOf : ObsT → Option Root) (scope : Option Scope) (query : Low.Domain)
    (before : StateG Root source KemSK)
    (result : (Low.Range query × RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Root) × StateG Root source KemSK)
    (supported : result ∈ support ((lowViewG lastOf scope query).run before)) :
    ClientExtends before result.2 := by
  change result ∈ support (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun view =>
    OracleComp.queryBind (.low view.parsed query) (fun reply =>
      pure ((reply.1, view), afterLowG lastOf scope query reply.1 reply.2 view before)))) at supported
  obtain ⟨view, suffix⟩ := PFunctor.FreeM.mem_support_liftBind.mp supported
  obtain ⟨reply, returned⟩ := PFunctor.FreeM.mem_support_liftBind.mp suffix
  have same := eq_of_mem_support_pure _ returned
  subst result
  exact low_extends lastOf scope query reply.1 reply.2 view before
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowViewG_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.lowViewG_extends

end Lower

/-! ### The four slot-client laws of initialG -/

section Client
variable {ObsT : Type}

/-- Each actual initialG query extends the core: low callbacks tick, a refused challenge ticks, and the read continuation keeps all earlier values and the flag. -/
theorem initial_grows (lastOf : ObsT → Option CellService.Handle) (refused : Option Nat) (bit : Bool)
    (query : (Combined).Domain) (before : StateGI CellService.Handle source KemSK)
    (result : (Combined).Range query × StateGI CellService.Handle source KemSK)
    (supported : result ∈ support ((initialG lastOf refused bit query).run before)) :
    ClientExtends before.core result.2.core := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      simp only [initialG, StateT.run] at supported
      obtain ⟨reached, actual, returned⟩ := mem_support_bind_peel _ _ supported
      have same := eq_of_mem_support_pure _ returned
      subst result
      exact lowG_extends lastOf none _ before.core reached actual
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run] at supported
        split at supported
        · obtain ⟨reached, actual, returned⟩ := mem_support_bind_peel _ _ supported
          have same := eq_of_mem_support_pure _ returned
          subst result
          exact lowViewG_extends lastOf none _ before.core reached actual
        · have same := eq_of_mem_support_pure _ supported
          subst result
          exact ⟨fun flagged => flagged, fun _ recorded => recorded⟩
  | inr request =>
    simp only [initialG, StateT.run] at supported
    obtain ⟨reached, actual, returned⟩ := mem_support_bind_peel _ _ supported
    have same := eq_of_mem_support_pure _ returned
    subst result
    change reached ∈ support (OracleComp.queryBind (spec := VSpec CellService.Handle ObsT source KemSK)
      (.read (designationPrefix before.transcript) request) (readK refused request before.core)) at actual
    obtain ⟨reply, actual⟩ := PFunctor.FreeM.mem_support_liftBind.mp actual
    exact ReadHistory.readK_extends refused request before.core reply reached actual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_grows

/-- Every read tail of one initialG query is the designation-prefix read of the current upper state, continued by the literal readK on the current core with the exact returned core. -/
theorem initial_read_continued (lastOf : ObsT → Option CellService.Handle) (refused : Option Nat) (bit : Bool)
    (query : (Combined).Domain) (before : StateGI CellService.Handle source KemSK)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec CellService.Handle ObsT source KemSK)
      ((Combined).Range query × StateGI CellService.Handle source KemSK))
    (found : ReadTail ((initialG lastOf refused bit query).run before) transcript request tail) :
    ReadContinued refused StateGI.core request tail ∧ transcript = designationPrefix before.transcript := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      have quiet : AllQueriesSatisfy ((initialG lastOf refused bit (.inl (.inl ordinary))).run before)
          ClientReadSyntax.Nonread := by
        simp only [initialG, StateT.run]
        exact allQueriesSatisfy_bind (lowG_nonread lastOf none _ before.core) (fun _ => allQueriesSatisfy_pure _ _)
      exact False.elim (ClientReadSyntax.nonread_tail _ quiet transcript request tail found)
    | inr challenge => cases challenge with
      | build session left right =>
        have quiet : AllQueriesSatisfy ((initialG lastOf refused bit (.inl (.inr (.build session left right)))).run before)
            ClientReadSyntax.Nonread := by
          simp only [initialG, StateT.run]
          split
          · exact allQueriesSatisfy_bind (lowViewG_nonread lastOf none _ before.core) (fun _ => allQueriesSatisfy_pure _ _)
          · exact allQueriesSatisfy_pure _ _
        exact False.elim (ClientReadSyntax.nonread_tail _ quiet transcript request tail found)
  | inr requested =>
    have shaped : ReadTail (OracleComp.queryBind (spec := VSpec CellService.Handle ObsT source KemSK)
        (.read (designationPrefix before.transcript) requested)
        (fun reply => readK refused requested before.core reply >>= fun result =>
          pure (result.1, { before with core := result.2 }))) transcript request tail := found
    generalize same : OracleComp.queryBind (spec := VSpec CellService.Handle ObsT source KemSK)
        (.read (designationPrefix before.transcript) requested)
        (fun reply => readK refused requested before.core reply >>= fun result =>
          pure (result.1, { before with core := result.2 })) = work at shaped
    cases shaped with
    | here =>
      change OracleComp.queryBind (spec := VSpec CellService.Handle ObsT source KemSK)
        (.read (designationPrefix before.transcript) requested)
        (fun reply => readK refused requested before.core reply >>= fun result =>
          pure (result.1, { before with core := result.2 })) = OracleComp.queryBind (.read transcript request) tail at same
      obtain ⟨queryEq, nextEq⟩ := ClientReadSyntax.query_bind_eq _ _ _ _ same
      cases queryEq
      cases nextEq
      refine ⟨⟨before.core, fun result => pure (result.1, { before with core := result.2 }), fun _ => rfl, ?_⟩, rfl⟩
      intro _reply after _actual result returned
      have exact := eq_of_mem_support_pure _ returned
      subst result
      exact SlotClient.extends_refl after.2
    | later query next answer found =>
      change OracleComp.queryBind (spec := VSpec CellService.Handle ObsT source KemSK)
        (.read (designationPrefix before.transcript) requested)
        (fun reply => readK refused requested before.core reply >>= fun result =>
          pure (result.1, { before with core := result.2 })) = OracleComp.queryBind query next at same
      obtain ⟨queryEq, nextEq⟩ := ClientReadSyntax.query_bind_eq _ _ _ _ same
      cases queryEq
      cases nextEq
      apply False.elim
      apply ClientReadSyntax.nonread_tail _ (allQueriesSatisfy_bind
        (ClientReadSyntax.readK_nonread refused requested before.core answer)
        (fun _ => allQueriesSatisfy_pure _ _)) transcript request tail
      assumption
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_read_continued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_read_continued

/-- Clause (i) of the initial slot client: every read of initialG uses the designation prefix of the current initial transcript. -/
theorem initial_read_transcript (lastOf : ObsT → Option CellService.Handle) (refused : Option Nat) (bit : Bool)
    (query : (Combined).Domain) (before : StateGI CellService.Handle source KemSK)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec CellService.Handle ObsT source KemSK)
      ((Combined).Range query × StateGI CellService.Handle source KemSK))
    (found : ReadTail ((initialG lastOf refused bit query).run before) transcript request tail) :
    transcript = designationPrefix before.transcript :=
  (initial_read_continued lastOf refused bit query before transcript request tail found).2
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_read_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_read_transcript

/-- The generic initial slot client: any observation decoder and refused handle, with the original pure decision and candidates. -/
theorem initial_slot_client_of (lastOf : ObsT → Option CellService.Handle) (refused : Option Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (target : Session budget) (winning : Bool) (guess : Value → Bool) (bit : Bool) :
    SlotClient (initialG (source := source) (KemSK := KemSK) lastOf refused bit) StateGI.core refused
      (initialOk crypto budget target winning guess bit) initialCandsU := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro query before transcript request tail found
    exact (initial_read_continued lastOf refused bit query before transcript request tail found).1
  · intro query before result supported
    exact initial_grows lastOf refused bit query before result supported
  · intro result accepted
    cases flagged : result.2.core.flag with
    | false => rfl
    | true =>
      simp only [initialOk, flagged, Bool.not_true, Bool.false_and, Bool.false_eq_true] at accepted
  · intro result value present
    exact List.mem_map.mpr ⟨value, present, rfl⟩
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_slot_client_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_slot_client_of

end Client

/-- The F-WP27a slot-client discipline for the canonical initialG at the actual Word observation decoder and the refused selected creation index. -/
theorem initial_slot_client (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) :
    SlotClient (initialG (source := source) (KemSK := KemSK) last (some target.2.val) bit)
      StateGI.core (some target.2.val) (initialOk crypto budget target winning guess bit) initialCandsU :=
  initial_slot_client_of last (some target.2.val) crypto budget target winning guess bit
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_slot_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_slot_client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
