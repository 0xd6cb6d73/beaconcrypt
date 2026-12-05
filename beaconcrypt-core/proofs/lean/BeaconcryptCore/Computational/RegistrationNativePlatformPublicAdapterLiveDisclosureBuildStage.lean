-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow
/-! Actual successful Build stage observations identify the same consumed source-token root as the installed peer. Real hash and signing observations remain in the tape; only their absence of a new birth is used when folding the private origin shadow. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage recorded)
open RegistrationNativePlatformPublicAdapterSourceEvents (Event)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth scan stageBirth)
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
abbrev Spec := RegistrationNativePlatformPublicAdapterBuildPublication.Spec
private theorem bind_apply {m : Type → Type} [Monad m] {S A B : Type}
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {m : Type → Type} [Monad m] {S A : Type} (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl


variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P S A : Type}
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P

omit material platform ed in
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S A B : Type}
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before

private theorem observe_query (implementation : QueryImpl Spec (StateT S (StateT P ProbComp)))
    (query : Spec.Domain) (before after : (S × Log) × P) (reply : Spec.Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPackedState.pack
        (recorded implementation (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage) query)).run before)) :
    ∃ current, ((reply, current), after.2) ∈ support (((implementation query).run before.1.1).run before.2) ∧
      after.1.2 = before.1.2 ++ (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage := by
  simp only [RegistrationNativePlatformPackedState.pack, recorded, StateT.run, map_apply,
    Functor.map_map, support_map] at supported
  obtain ⟨⟨⟨value, current⟩, external⟩, called, same⟩ := supported
  have valueEq : value = reply := congrArg Prod.fst same
  cases valueEq
  have afterEq : ((current, before.1.2 ++ (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage), external) = after := congrArg Prod.snd same
  cases afterEq
  exact ⟨current, called, rfl⟩

private def Tail : Spec.Domain → Prop
  | .inl _ => False
  | .inr _ => True

private theorem quiet_observation (query : Spec.Domain) (allowed : Tail query) (reply : Spec.Range query)
    (before : Shadow) :
    scan ((RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map
      (Event.stage (n := n) (KemSK := KemSK) (R := R) (P := P))) before = before := by
  cases query with
  | inl initial => exact allowed.elim
  | inr query => cases query with
    | inr view => rfl
    | inl query => cases query <;> rfl

private theorem quiet_program (implementation : QueryImpl Spec (StateT S (StateT P ProbComp)))
    (work : OracleComp Spec A) (allowed : work.AllQueriesSatisfy Tail)
    (before after : (S × Log) × P) (answer : A) (seed : Shadow)
    (supported : (answer, after) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
        (recorded implementation (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage) query)) work).run before)) :
    scan after.1.2 seed = scan before.1.2 seed := by
  induction work using OracleComp.inductionOn generalizing before after answer with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    have later := ih reply (allowed.2 reply) middle after answer continued
    obtain ⟨_, _, tape⟩ := observe_query implementation query before middle reply called
    rw [tape, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append,
      quiet_observation query allowed.1] at later
    exact later

omit material platform ed in
private theorem continueWith_safe {Input : Type} (action : RustM Input)
    (next : Input → OracleComp Spec (RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))))
    (allowed : ∀ value, (next value).AllQueriesSatisfy Tail) :
    (RegistrationNativePlatformServerPublication.continueWith action next).AllQueriesSatisfy Tail := by
  cases action with
  | fail error | div => exact allQueriesSatisfy_pure _ _
  | ok value => exact allowed value

omit material platform ed in
private theorem continueResult_safe {Input : Type} (action : RustM (core.result.Result Input pqxdh.ServerState))
    (next : Input → OracleComp Spec (RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))))
    (allowed : ∀ value, (next value).AllQueriesSatisfy Tail) :
    (RegistrationNativePlatformServerPublication.continueResult action next).AllQueriesSatisfy Tail := by
  cases action with
  | fail error | div => exact allQueriesSatisfy_pure _ _
  | ok result => cases result with
    | Err previous => exact allQueriesSatisfy_pure _ _
    | Ok value => exact allowed value

omit material platform ed in
private theorem publication_safe (pending : registration.ServerResponseHash) :
    (RegistrationNativePlatformServerPublication.program (m := OracleComp Spec)
      (fun query => Spec.query (.inr (.inl query))) (fun view => Spec.query (.inr (.inr view))) pending).AllQueriesSatisfy Tail := by
  unfold RegistrationNativePlatformServerPublication.program
  apply continueWith_safe
  intro request
  apply allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial)
  intro digest
  apply continueResult_safe
  intro signing
  unfold RegistrationNativePlatformServerPublication.signing
  apply continueWith_safe
  intro signRequest
  apply allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial)
  intro signature
  apply continueResult_safe
  intro ready
  unfold RegistrationNativePlatformServerPublication.ready
  apply continueWith_safe
  intro view
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial)
    (fun _ => allQueriesSatisfy_pure _ _)

/-- The complete successful observed publication has the one actual first-record birth, with its actual primitive support and every later hash/sign/writer effect retained. -/
theorem publication (implementation : QueryImpl Spec (StateT S (StateT P ProbComp)))
    (initial : registration.ServerInitialKdf) (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (before after : (S × Log) × P) (seed : Shadow)
    (supported : (.ok (.Ok published), after) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
        (recorded implementation (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage) query))
        (RegistrationNativePlatformPublicAdapterBuildStages.code initial)).run before)) :
    ∃ hashed recordAfter recordPlatform,
      ((.ok (.Ok hashed), recordAfter), recordPlatform) ∈ support
        (((implementation (.inl initial)).run before.1.1).run before.2) ∧
      published.kernel = hashed.kernel ∧
      scan after.1.2 seed = {scan before.1.2 seed with
        pending := some ⟨(scan before.1.2 seed).position, .server initial hashed⟩} := by
  let interpreted : QueryImpl Spec (StateT ((S × Log) × P) ProbComp) := fun query => RegistrationNativePlatformPackedState.pack
    (recorded implementation (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage) query)
  obtain ⟨hashed, middle, called, continued, kernel⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut.first_record interpreted initial published before after supported
  obtain ⟨recordAfter, actual, tape⟩ := observe_query implementation (.inl initial) before middle (.ok (.Ok hashed)) called
  have moved : scan after.1.2 seed = scan middle.1.2 seed := by
    apply quiet_program implementation _ (publication_safe hashed) middle after (.ok (.Ok published)) seed
    simpa only [RegistrationNativePlatformServerPublication.program_interpret, simulateQ_spec_query] using continued
  refine ⟨hashed, recordAfter, middle.2, actual, kernel, ?_⟩
  rw [moved, tape, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  rfl

omit material platform ed in
private def frame (state : Shadow) := (state.position, state.roots)

omit material platform ed in
private theorem frame_stage (selected : Stage) (before : Shadow) :
    frame (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.stage selected before) = frame before := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.stage
  split <;> rfl

private theorem frame_stages (stages : List Stage) (before : Shadow) :
    frame (scan (stages.map (Event.stage (n := n) (KemSK := KemSK) (R := R) (P := P))) before) = frame before := by
  induction stages generalizing before with
  | nil => rfl
  | cons selected rest ih =>
    exact (ih (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.stage selected before)).trans (frame_stage selected before)

private theorem stages_only (implementation : QueryImpl Spec (StateT S (StateT P ProbComp)))
    (work : OracleComp Spec A) (before after : (S × Log) × P) (answer : A)
    (supported : (answer, after) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
        (recorded implementation (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage) query)) work).run before)) :
    ∃ stages : List Stage, after.1.2 = before.1.2 ++ stages.map Event.stage := by
  induction work using OracleComp.inductionOn generalizing before after answer with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨[], by rw [List.map_nil, List.append_nil]⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    obtain ⟨tail, later⟩ := ih reply middle after answer continued
    obtain ⟨_, _, tape⟩ := observe_query implementation query before middle reply called
    refine ⟨RegistrationNativePlatformPublicAdapterBuildStages.observation query reply ++ tail, ?_⟩
    rw [later, tape, List.map_append, List.append_assoc]

private theorem stages_frame (implementation : QueryImpl Spec (StateT S (StateT P ProbComp)))
    (work : OracleComp Spec A) (before after : (S × Log) × P) (answer : A) (seed : Shadow)
    (supported : (answer, after) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
        (recorded implementation (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map Event.stage) query)) work).run before)) :
    frame (scan after.1.2 seed) = frame (scan before.1.2 seed) := by
  obtain ⟨stages, tape⟩ := stages_only implementation work before after answer supported
  rw [tape, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  exact frame_stages stages _

open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformSdkReification (Backend)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
variable {I E Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "note" => Event.stage (n := n) (KemSK := KemSK) (R := R) (P := P)
local notation "body" => RegistrationNativePlatformPublicAdapterBuildPublication.handler coins setup codec configuration.keyView
  configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential) writer
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
  coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
  (RegistrationNativeMldsa.owned source credential) writer originalContainers note configuration.view
local notation "Packed" => (Backend n KemSK × Log) × P

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem complete_frame (self : Server) (initial : registration.ServerInitialKdf)
    (reply : Publication × RustM AdapterPublicServerBuildBody.Reply) (before after : Packed) (seed : Shadow)
    (supported : (reply, after) ∈ support ((implementation (.inr (.inr (.inr (self, initial))))).run before)) :
    frame (scan after.1.2 seed) = frame (scan before.1.2 seed) := by
  have actual := (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported
  change ((reply, after.1), after.2) ∈ support
    (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete note coins setup codec configuration.keyView
      configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential) writer
      originalContainers self initial).run before.1).run before.2) at actual
  simp only [RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete, StateT.run, bind_apply, pure_apply,
    mem_support_bind_iff, mem_support_pure_iff] at actual
  obtain ⟨⟨⟨published, stageAfter⟩, middlePlatform⟩, called, ⟨word, finalPlatform⟩, _installed, same⟩ := actual
  have tapeEq := congrArg (fun output => output.1.2.2) same
  dsimp only at tapeEq
  have packed : (published, (stageAfter, middlePlatform)) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
        (recorded body (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map note) query))
        (RegistrationNativePlatformPublicAdapterBuildStages.code initial)).run before) := by
    rw [← RegistrationNativePlatformPackedState.simulate_pack]
    change (published, (stageAfter, middlePlatform)) ∈ support
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (((RegistrationNativePlatformPublicAdapterBuildStageLog.physical coins setup codec configuration.keyView
          configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential) writer note initial).run before.1).run before.2))
    rw [support_map]
    exact ⟨((published, stageAfter), middlePlatform), called, rfl⟩
  rw [tapeEq]
  exact stages_frame body _ before (stageAfter, middlePlatform) published seed packed

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem lifted_frame (work : StateT (Backend n KemSK) (StateT P ProbComp) A)
    (before after : Packed) (answer : A) (seed : Shadow)
    (supported : (answer, after) ∈ support
      ((RegistrationNativePlatformPackedState.pack
        (fun previous => (fun result => (result.1, (result.2, previous.2))) <$> work.run previous.1)).run before)) :
    frame (scan after.1.2 seed) = frame (scan before.1.2 seed) := by
  simp only [RegistrationNativePlatformPackedState.pack, StateT.run, map_apply,
    Functor.map_map, support_map] at supported
  obtain ⟨inner, _called, same⟩ := supported
  have tape : before.1.2 = after.1.2 := congrArg (fun result => result.2.1.2) same
  rw [← tape]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem query_frame (query : RegistrationNativePlatformPublicAdapterBuildProgram.Spec.Domain)
    (before after : Packed) (answer : RegistrationNativePlatformPublicAdapterBuildProgram.Spec.Range query) (seed : Shadow)
    (supported : (answer, after) ∈ support ((implementation query).run before)) :
    frame (scan after.1.2 seed) = frame (scan before.1.2 seed) := by
  cases query with
  | inl self =>
    exact lifted_frame _ before after answer seed supported
  | inr query => cases query with
    | inl pair => exact lifted_frame _ before after answer seed supported
    | inr query => cases query with
      | inl known => exact lifted_frame _ before after answer seed supported
      | inr pair => exact complete_frame configuration credential pair.1 pair.2 answer before after seed supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem path_frame (before after : Packed)
    (calls : List (RegistrationNativeStageTrace.Call RegistrationNativePlatformPublicAdapterBuildProgram.Spec Packed))
    (path : RegistrationNativeStageTrace.Path implementation before calls after) (seed : Shadow) :
    frame (scan after.1.2 seed) = frame (scan before.1.2 seed) := by
  induction path with
  | nil => rfl
  | cons call called rest last following ih =>
    exact ih.trans (query_frame configuration credential call.query call.before call.after call.reply seed called)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem complete_birth (self current : Server) (initial : registration.ServerInitialKdf)
    (publishedResult : Publication) (response : beaconcrypt_public_wrapper.server.RegResponse)
    (before after : Packed) (seed : Shadow)
    (supported : ((publishedResult, .ok (.Some response, current)), after) ∈ support
      ((implementation (.inr (.inr (.inr (self, initial))))).run before)) :
    ∃ hashed, scan after.1.2 seed = {scan before.1.2 seed with
      pending := some ⟨(scan before.1.2 seed).position, .server initial hashed⟩} := by
  have actual := (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported
  change (((publishedResult, .ok (.Some response, current)), after.1), after.2) ∈ support
    (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete note coins setup codec configuration.keyView
      configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential) writer
      originalContainers self initial).run before.1).run before.2) at actual
  simp only [RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete, StateT.run, bind_apply, pure_apply,
    mem_support_bind_iff, mem_support_pure_iff] at actual
  obtain ⟨⟨⟨published, stageAfter⟩, middlePlatform⟩, called, ⟨word, finalPlatform⟩, installed, same⟩ := actual
  have wordEq := congrArg (fun output => output.1.1.2) same
  have platformEq := congrArg Prod.snd same
  have tapeEq := congrArg (fun output => output.1.2.2) same
  dsimp only at wordEq platformEq tapeEq installed
  rw [← wordEq, ← platformEq] at installed
  obtain ⟨value, _pending, publishedEq, _began, _installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.publication_cut
      self published response current middlePlatform after.2 installed
  rw [publishedEq] at called
  have packed : (.ok (.Ok value), (stageAfter, middlePlatform)) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
        (recorded body (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map note) query))
        (RegistrationNativePlatformPublicAdapterBuildStages.code initial)).run before) := by
    rw [← RegistrationNativePlatformPackedState.simulate_pack]
    change (.ok (.Ok value), (stageAfter, middlePlatform)) ∈ support
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (((RegistrationNativePlatformPublicAdapterBuildStageLog.physical coins setup codec configuration.keyView
          configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential) writer note initial).run before.1).run before.2))
    rw [support_map]
    exact ⟨((.ok (.Ok value), stageAfter), middlePlatform), called, rfl⟩
  obtain ⟨hashed, _, _, _record, _kernel, traced⟩ := publication body initial value before (stageAfter, middlePlatform) seed packed
  exact ⟨hashed, by simpa only [tapeEq] using traced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual full successful configured Builder's chronological stage fold assigns the exact consumed source-token root, while retaining every hash/sign stage and the full prior root inventory. -/
theorem program (self current : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (published : Option Publication)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (before after : Packed) (seed : Shadow)
    (supported : ((published, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    ∃ initial hashed,
      (⟨initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root ∧
      scan after.1.2 seed = {scan before.1.2 seed with
        pending := some ⟨(scan before.1.2 seed).position, .server initial hashed⟩} := by
  obtain ⟨cut⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.source_cut
    implementation published response current self token data before after supported
  obtain ⟨pin, availability, application, began⟩ := cut.permitted.2
  have pending := RegistrationAd.server_admission_pending self.control pin availability token.registration.agreement application cut.initial began
  have root : (⟨cut.initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root := by
    rw [pending]
    rfl
  obtain ⟨hashed, traced⟩ := complete_birth configuration credential cut.selected current cut.initial cut.published response cut.middle after seed cut.called
  have beforeFrame := path_frame configuration credential before cut.middle cut.leading cut.path seed
  have roots := congrArg Prod.snd beforeFrame
  have position := congrArg Prod.fst beforeFrame
  dsimp only [frame] at roots position
  refine ⟨cut.initial, hashed, root, ?_⟩
  rw [traced]
  change (⟨_, some ⟨_, _⟩, _⟩ : Shadow) = ⟨_, some ⟨_, _⟩, _⟩
  rw [position, roots]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same actual successful Build cut retains the complete consumed agreement in its original initializer equation. The reached initial and scanned first-record birth are the same witnesses. -/
theorem program_began (self current : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (published : Option Publication)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (before after : Packed) (seed : Shadow)
    (supported : ((published, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    ∃ initial hashed,
      (∃ pin availability application,
        RegistrationAd.ServerAdmission self.control pin availability token.registration.agreement application initial) ∧
      (⟨initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root ∧
      scan after.1.2 seed = {scan before.1.2 seed with
        pending := some ⟨(scan before.1.2 seed).position, .server initial hashed⟩} := by
  obtain ⟨cut⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.source_cut
    implementation published response current self token data before after supported
  obtain ⟨pin, availability, application, began⟩ := cut.permitted.2
  have pending := RegistrationAd.server_admission_pending self.control pin availability token.registration.agreement application cut.initial began
  have root : (⟨cut.initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root := by
    rw [pending]
    rfl
  obtain ⟨hashed, traced⟩ := complete_birth configuration credential cut.selected current cut.initial cut.published response cut.middle after seed cut.called
  have beforeFrame := path_frame configuration credential before cut.middle cut.leading cut.path seed
  have roots := congrArg Prod.snd beforeFrame
  have position := congrArg Prod.fst beforeFrame
  dsimp only [frame] at roots position
  refine ⟨cut.initial, hashed, ⟨pin, availability, application, began⟩, root, ?_⟩
  rw [traced]
  change (⟨_, some ⟨_, _⟩, _⟩ : Shadow) = ⟨_, some ⟨_, _⟩, _⟩
  rw [position, roots]

local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The active actual source operation retains its real first-record stage at the root of its consumed token, with the full chronological tape folded directly. -/
theorem active (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before)) :
    ∃ initial hashed,
      (⟨initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root ∧
      scan backend.2.2 seed = {scan before.backend.2.2 seed with
        pending := some ⟨(scan before.backend.2.2 seed).position, .server initial hashed⟩} := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨published, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (some response, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (some response, objects) at returned
    cases returned
  | ok word =>
    rcases word with ⟨optional, current⟩
    cases optional with
    | none =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have impossible := congrArg Prod.fst returned
      change none = some response at impossible
      cases impossible
    | some sourceResponse =>
      let owned := configuration.view.mldsa (platform.arcView before.server.identity).mldsa_identity
      have packed : ((published, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
            coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
            (RegistrationNativeMldsa.owned source owned) writer originalContainers note configuration.view)
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1)) := by
        change ((published, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
            (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note
              coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
              (RegistrationNativeMldsa.owned source owned) writer configuration.view originalContainers query))
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1))
        rw [← RegistrationNativePlatformPackedState.simulate_pack]
        exact (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
      have tapeEq : eventsAfter = backend.2.2 := congrArg (fun result => result.2.2.2) same
      obtain ⟨initial, hashed, root, traced⟩ := program configuration owned before.server current token data published
        sourceResponse ((before.backend.1, before.backend.2.2), before.backend.2.1)
        ((primitiveAfter, eventsAfter), platformAfter) seed packed
      exact ⟨initial, hashed, root, by simpa only [tapeEq] using traced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Successful active source Build retains the original consumed agreement in the exact begin equation for its own scanned first-record initial. -/
theorem active_began (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before)) :
    ∃ initial hashed,
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability token.registration.agreement application initial) ∧
      (⟨initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root ∧
      scan backend.2.2 seed = {scan before.backend.2.2 seed with
        pending := some ⟨(scan before.backend.2.2 seed).position, .server initial hashed⟩} := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨published, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (some response, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (some response, objects) at returned
    cases returned
  | ok word =>
    rcases word with ⟨optional, current⟩
    cases optional with
    | none =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have impossible := congrArg Prod.fst returned
      change none = some response at impossible
      cases impossible
    | some sourceResponse =>
      let owned := configuration.view.mldsa (platform.arcView before.server.identity).mldsa_identity
      have packed : ((published, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
            coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
            (RegistrationNativeMldsa.owned source owned) writer originalContainers note configuration.view)
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1)) := by
        change ((published, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
            (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note
              coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
              (RegistrationNativeMldsa.owned source owned) writer configuration.view originalContainers query))
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1))
        rw [← RegistrationNativePlatformPackedState.simulate_pack]
        exact (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
      have tapeEq : eventsAfter = backend.2.2 := congrArg (fun result => result.2.2.2) same
      obtain ⟨initial, hashed, began, root, traced⟩ := program_began configuration owned before.server current token data published
        sourceResponse ((before.backend.1, before.backend.2.2), before.backend.2.1)
        ((primitiveAfter, eventsAfter), platformAfter) seed packed
      exact ⟨initial, hashed, ⟨before.server.control, began⟩, root, by simpa only [tapeEq] using traced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Successful actual configured Build chooses its own live successful-session handle and records that exact token's root in its own source first-record stage. -/
theorem operation (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    ∃ token initial hashed, before.tokens handle = some token ∧
      (⟨initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root ∧
      scan backend.2.2 seed = {scan before.backend.2.2 seed with
        pending := some ⟨(scan before.backend.2.2 seed).position, .server initial hashed⟩} := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none => simp [selected] at supported
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none => simp [converted] at supported
    | some application =>
      rw [converted] at supported
      obtain ⟨initial, hashed, root, traced⟩ := active configuration token (.Some application)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend seed supported
      exact ⟨token, initial, hashed, rfl, root, traced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual successful handle lookup, complete consumed agreement, initializer equation and scanned birth are retained jointly from the same source operation. -/
theorem operation_began (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    ∃ token initial hashed, before.tokens handle = some token ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability token.registration.agreement application initial) ∧
      (⟨initial.pending.request.input⟩ : RatchetChain) = token.registration.agreement.root ∧
      scan backend.2.2 seed = {scan before.backend.2.2 seed with
        pending := some ⟨(scan before.backend.2.2 seed).position, .server initial hashed⟩} := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none => simp [selected] at supported
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none => simp [converted] at supported
    | some application =>
      rw [converted] at supported
      obtain ⟨initial, hashed, began, root, traced⟩ := active_began configuration token (.Some application)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend seed supported
      exact ⟨token, initial, hashed, rfl, began, root, traced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- All actual source Builder leaves and complete continuations preserve earlier root receipts and the callback clock, on every Rust outcome. -/
theorem program_frame (work : OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec A)
    (before after : Packed) (answer : A) (seed : Shadow)
    (supported : (answer, after) ∈ support ((simulateQ implementation work).run before)) :
    (scan after.1.2 seed).roots = (scan before.1.2 seed).roots ∧
      (scan after.1.2 seed).position = (scan before.1.2 seed).position := by
  have kept := PqxdhRecordLiftFlat.support_keep_oracle implementation
    (fun current => frame (scan current.1.2 seed) = frame (scan before.1.2 seed))
    (by
      intro query current prior packet called
      exact (query_frame configuration credential query current packet.2 packet.1 seed called).trans prior)
    work before rfl (answer, after) supported
  exact ⟨congrArg Prod.snd kept, congrArg Prod.fst kept⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Both successful and refused active actual Build calls preserve the actual old root table and callback clock. -/
theorem active_frame (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before)) :
    (scan backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots ∧
      (scan backend.2.2 seed).position = (scan before.backend.2.2 seed).position := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨published, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (response, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (response, objects) at returned
    cases returned
  | ok word =>
    rcases word with ⟨optional, current⟩
    let owned := configuration.view.mldsa (platform.arcView before.server.identity).mldsa_identity
    have packed : ((published, .ok (optional, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
          coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
          (RegistrationNativeMldsa.owned source owned) writer originalContainers note configuration.view)
          (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
          ((before.backend.1, before.backend.2.2), before.backend.2.1)) := by
      change ((published, .ok (optional, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
        ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
          (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note
            coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
            (RegistrationNativeMldsa.owned source owned) writer configuration.view originalContainers query))
          (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
          ((before.backend.1, before.backend.2.2), before.backend.2.1))
      rw [← RegistrationNativePlatformPackedState.simulate_pack]
      exact (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
    have tapeEq : eventsAfter = backend.2.2 := congrArg (fun result => result.2.2.2) same
    have kept := program_frame configuration owned (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)
      ((before.backend.1, before.backend.2.2), before.backend.2.1) ((primitiveAfter, eventsAfter), platformAfter)
      (published, .ok (optional, current)) seed packed
    simpa only [tapeEq] using kept

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal configured Build operation preserves all existing source root receipts and the current callback clock for every normal optional result. -/
theorem operation_frame (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    (scan backend.2.2 seed).roots = (scan before.backend.2.2 seed).roots ∧
      (scan backend.2.2 seed).position = (scan before.backend.2.2 seed).position := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none =>
    simp only [selected, mem_support_pure_iff] at supported
    have tapeEq := congrArg (fun result => result.2.2.2) supported
    rw [tapeEq]
    exact ⟨rfl, rfl⟩
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none =>
      simp only [converted, mem_support_pure_iff] at supported
      have tapeEq := congrArg (fun result => result.2.2.2) supported
      rw [tapeEq]
      exact ⟨rfl, rfl⟩
    | some application =>
      rw [converted] at supported
      exact active_frame configuration token (.Some application)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend seed supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.program_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.active_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.active_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.program_began' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.program_began

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.active_began' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.active_began

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_began' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildStage.operation_began
