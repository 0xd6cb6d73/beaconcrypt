-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Normal refusal by the complete actual source Builder preserves every existing peer entry. The proof retains real failed publication and reservation effects and uses only the reached standard map-entry and insertion footprints. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
private theorem bind_apply {m : Type → Type} [Monad m] {S A B : Type}
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {m : Type → Type} [Monad m] {S A : Type} (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl


section Generic
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
open AdapterPublicWrapperStorage
variable {S : Type}
variable (impl : QueryImpl RegistrationNativePlatformPublicAdapterBuildProgram.Spec (StateT S ProbComp))
variable (views : Views)
variable (reserve : ∀ known result before after,
  (.ok result, after) ∈ support ((impl (.inr (.inr (.inl known)))).run before) →
  PeerReserve views known result)
variable (complete : ∀ self initial publication current before after,
  ((publication, .ok (.None, current)), after) ∈ support ((impl (.inr (.inr (.inr (self, initial))))).run before) →
  views.peer current.known_ids = views.peer self.known_ids)

private def returned {A : Type} (result : RustM A) (next : A → OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word) :
    OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word :=
  match result with
  | .fail error => pure (none, .fail error)
  | .div => pure (none, .div)
  | .ok value => next value

private def checked {A Error : Type} (self : Server) (result : RustM (core.result.Result A Error))
    (next : A → OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word) :
    OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word :=
  match result with
  | .fail error => pure (none, .fail error)
  | .div => pure (none, .div)
  | .ok (.Err _) => pure (none, .ok (.None, self))
  | .ok (.Ok value) => next value

private theorem pure_none (self current : Server) (publication : Option Publication) (before after : S)
    (supported : ((publication, .ok (.None, current)), after) ∈ support
      ((simulateQ impl (pure (none, .ok (.None, self)) : OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
  have same := congrArg Prod.snd (RustM.ok.inj (congrArg (fun result => result.1.2) supported))
  cases same
  rfl

private theorem returned_none {A : Type} (self current : Server) (publication : Option Publication)
    (action : RustM A) (next : A → OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word)
    (before after : S)
    (later : ∀ value, ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (next value)).run before) →
      views.peer current.known_ids = views.peer self.known_ids)
    (supported : ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (returned action next)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  cases action with
  | fail error | div => simp [returned, simulateQ_pure, StateT.run_pure] at supported
  | ok value => exact later value supported

private theorem checked_none {A Error : Type} (self current : Server) (publication : Option Publication)
    (action : RustM (core.result.Result A Error))
    (next : A → OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word)
    (before after : S)
    (later : ∀ value, ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (next value)).run before) →
      views.peer current.known_ids = views.peer self.known_ids)
    (supported : ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (checked self action next)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  cases action with
  | fail error | div => simp [checked, simulateQ_pure, StateT.run_pure] at supported
  | ok result => cases result with
    | Err error => exact pure_none impl views self current publication before after supported
    | Ok value => exact later value supported

include reserve complete in
private theorem reserved_none (self current : Server) (initial : registration.ServerInitialKdf)
    (publication : Option Publication) (before after : S)
    (supported : ((publication, .ok (.None, current)), after) ∈ support
      ((simulateQ impl (RegistrationNativePlatformPublicAdapterBuildProgram.reserved self initial)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  unfold RegistrationNativePlatformPublicAdapterBuildProgram.reserved at supported
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
  change ((publication, .ok (.None, current)), after) ∈ support
    ((simulateQ impl (returned reply fun result =>
      match result.1 with
      | .Err _ => pure (none, .ok (.None, {self with known_ids := result.2}))
      | .Ok _ => (fun result => (some result.1, result.2)) <$>
          RegistrationNativePlatformPublicAdapterBuildProgram.Spec.query (.inr (.inr (.inr ({self with known_ids := result.2}, initial)))))).run middle) at continued
  cases reply with
  | fail error | div => simp [returned, simulateQ_pure, StateT.run_pure] at continued
  | ok result =>
    simp only [returned] at continued
    rcases result with ⟨allocated, known⟩
    have preserved : views.peer known = views.peer self.known_ids := funext (reserve self.known_ids (allocated, known) before middle called)
    cases allocated with
    | Err error =>
      exact (pure_none impl views {self with known_ids := known} current publication middle after continued).trans preserved
    | Ok unused =>
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at continued
      obtain ⟨⟨⟨published, word⟩, final⟩, completed, same⟩ := continued
      have wordEq := congrArg (fun result => result.1.2) same
      have finalEq := congrArg Prod.snd same
      dsimp only at wordEq finalEq
      rw [wordEq, finalEq] at completed
      exact (complete {self with known_ids := known} initial published current middle after completed).trans preserved

private def lookupCode (self : Server) (pending : peer.CompletionLookup) (plaintext : Slice U8) :
    OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word :=
  returned pending.request fun identifier =>
  returned (CoreModels.core.slice.Slice.len plaintext) fun size =>
  returned (transport.registration_response_len size identifier) fun optional =>
    match optional with
    | .None => pure (none, .ok (.None, self))
    | .Some _ => do
      let reply ← RegistrationNativePlatformPublicAdapterBuildProgram.Spec.query (.inr (.inl (self.known_ids, identifier)))
      returned reply fun occupied => checked self (pending.resume occupied)
        (RegistrationNativePlatformPublicAdapterBuildProgram.adHash self)

private def programCode (self : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) :
    OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word :=
  returned (transport.normalize_registration_application data) fun application =>
  returned (beaconcrypt_public_wrapper.server.registration_application_bytes application) fun plaintext => do
    let reply ← RegistrationNativePlatformPublicAdapterBuildProgram.Spec.query (.inl (.inl self))
    returned reply fun optional => match optional with
      | .None => pure (none, .ok (.None, self))
      | .Some pin => checked self (peer.begin_completion_lookup self.control pin token.registration plaintext)
          (fun pending => RegistrationNativePlatformPublicAdapterBuildProgram.lookup self pending plaintext)

private def adHashCode (self : Server) (pending : registration.ServerAdHash) :
    OracleComp RegistrationNativePlatformPublicAdapterBuildProgram.Spec AdapterPublicServerBuildTrace.Word :=
  returned pending.request fun request => do
    let reply ← RegistrationNativePlatformPublicAdapterBuildProgram.Spec.query (.inl (.inr request))
    returned reply fun digest => checked self (pending.resume digest)
      (RegistrationNativePlatformPublicAdapterBuildProgram.reserved self)

include reserve complete in
private theorem adHash_none (self current : Server) (pending : registration.ServerAdHash)
    (publication : Option Publication) (before after : S)
    (supported : ((publication, .ok (.None, current)), after) ∈ support
      ((simulateQ impl (RegistrationNativePlatformPublicAdapterBuildProgram.adHash self pending)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  change ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (adHashCode self pending)).run before) at supported
  unfold adHashCode at supported
  apply returned_none impl views self current publication pending.request _ before after _ supported
  intro request supported
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, _called, continued⟩ := supported
  apply returned_none impl views self current publication reply _ middle after _ continued
  intro digest supported
  exact checked_none impl views self current publication (pending.resume digest) _ middle after
    (fun initial => reserved_none impl views reserve complete self current initial publication middle after) supported

include reserve complete in
private theorem lookup_none (self current : Server) (pending : peer.CompletionLookup) (plaintext : Slice U8)
    (publication : Option Publication) (before after : S)
    (supported : ((publication, .ok (.None, current)), after) ∈ support
      ((simulateQ impl (RegistrationNativePlatformPublicAdapterBuildProgram.lookup self pending plaintext)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  change ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (lookupCode self pending plaintext)).run before) at supported
  unfold lookupCode at supported
  apply returned_none impl views self current publication pending.request _ before after _ supported
  intro identifier supported
  apply returned_none impl views self current publication (CoreModels.core.slice.Slice.len plaintext) _ before after _ supported
  intro size supported
  apply returned_none impl views self current publication (transport.registration_response_len size identifier) _ before after _ supported
  intro optional supported
  cases optional with
  | none => exact pure_none impl views self current publication before after supported
  | some capacity =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, _called, continued⟩ := supported
    apply returned_none impl views self current publication reply _ middle after _ continued
    intro occupied supported
    exact checked_none impl views self current publication (pending.resume occupied) _ middle after
      (fun pending => adHash_none impl views reserve complete self current pending publication middle after) supported

include reserve complete in
private theorem program_none (self current : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (publication : Option Publication) (before after : S)
    (supported : ((publication, .ok (.None, current)), after) ∈ support
      ((simulateQ impl (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    views.peer current.known_ids = views.peer self.known_ids := by
  change ((publication, .ok (.None, current)), after) ∈ support ((simulateQ impl (programCode self token data)).run before) at supported
  unfold programCode at supported
  apply returned_none impl views self current publication (transport.normalize_registration_application data) _ before after _ supported
  intro application supported
  apply returned_none impl views self current publication (beaconcrypt_public_wrapper.server.registration_application_bytes application) _ before after _ supported
  intro plaintext supported
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, _called, continued⟩ := supported
  apply returned_none impl views self current publication reply _ middle after _ continued
  intro optional supported
  cases optional with
  | none => exact pure_none impl views self current publication middle after supported
  | some pin =>
    exact checked_none impl views self current publication (peer.begin_completion_lookup self.control pin token.registration plaintext)
      _ middle after (fun pending => lookup_none impl views reserve complete self current pending plaintext publication middle after) supported
end Generic

variable {n : Nat} {I KemSK P E R Error Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
open RegistrationNativePlatformSdkReification (Backend)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open AdapterPublicWrapperStorage
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
  coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
  (RegistrationNativeMldsa.owned source credential) writer originalContainers


attribute [local irreducible] RegistrationNativePlatformPublicAdapterBuildSource.handler

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem installer_none (self current : Server) (pending : peer.PeerInsert (alloc.vec.Vec U8))
    (publicKey : ed.PublicKey)
    (parsed : beaconcrypt_crypto.crypto_sign.PublicKey.from_bytes
      pending.peer.binding.beacon_identity_public_key.to_slice = .ok (.Ok publicKey))
    (before after : P)
    (supported : (.ok (.None, current), after) ∈ support
      (((AdapterPublicServerBuildBody.install (m := StateT P ProbComp) self pending).run).run before)) :
    configuration.views.peer current.known_ids = configuration.views.peer self.known_ids := by
  obtain ⟨entryReply, entryNormal, entryFootprint, insertNormal⟩ := configuration.peerInstall self pending publicKey
  rw [AdapterPublicServerInstall.install self pending publicKey parsed] at supported
  unfold AdapterPublicServerInstall.afterParse at supported
  rw [entryNormal, pure_bind] at supported
  cases entryEq : entryReply with
  | mk entry back =>
    rw [entryEq] at supported
    cases entry with
    | Occupied selected =>
      simp only [RustT.run_pure, StateT.run_pure, mem_support_pure_iff] at supported
      have currentEq : current = {self with known_ids := back (.Occupied selected)} :=
        (congrArg (fun result => result.2) (RustM.ok.inj (congrArg Prod.fst supported)))
      rw [currentEq]
      have footprint := entryFootprint
      rw [entryEq] at footprint
      exact funext footprint.2
    | Vacant selected =>
      obtain ⟨result, inserted, _footprint⟩ := insertNormal selected back entryEq
      dsimp only at supported
      rw [inserted, pure_bind] at supported
      simp [RustT.run_pure, StateT.run_pure] at supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem publication_none (self current : Server) (publication : Publication)
    (before after : P)
    (supported : (.ok (.None, current), after) ∈ support
      ((AdapterPublicServerPublication.afterPublication (m := StateT P ProbComp) self publication).run before)) :
    configuration.views.peer current.known_ids = configuration.views.peer self.known_ids := by
  cases publication with
  | fail error | div => simp [AdapterPublicServerPublication.afterPublication, StateT.run_pure] at supported
  | ok result => cases result with
    | Err previous =>
      simp only [AdapterPublicServerPublication.afterPublication, StateT.run_pure, mem_support_pure_iff] at supported
      have same := congrArg Prod.snd (RustM.ok.inj (congrArg Prod.fst supported))
      cases same
      rfl
    | Ok published =>
      change (.ok (.None, current), after) ∈ support
        (((AdapterPublicServerBuildBody.checked (m := StateT P ProbComp) self (peer.begin_peer_insert self.control published)
          (AdapterPublicServerBuildBody.install self)).run).run before) at supported
      rw [AdapterPublicServerRecord.checked] at supported
      cases began : peer.begin_peer_insert self.control published with
      | fail error | div => simp [began, AdapterPublicServerRecord.resumeResult, StateT.run_pure] at supported
      | ok result => cases result with
        | Err previous =>
          simp only [began, AdapterPublicServerRecord.resumeResult, StateT.run_pure, mem_support_pure_iff] at supported
          have same := congrArg Prod.snd (RustM.ok.inj (congrArg Prod.fst supported))
          cases same
          rfl
        | Ok pending =>
          obtain ⟨publicKey, parsed⟩ := RegistrationNativePlatformPublicAdapterPinArrays.parsed configuration.view configuration.pins
            pending.peer.binding.beacon_identity_public_key
          exact installer_none configuration self current pending publicKey parsed before after
            (by simpa only [began, AdapterPublicServerRecord.resumeResult] using supported)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem complete_none (note : Stage → Log) (self current : Server) (initial : registration.ServerInitialKdf)
    (publication : Publication) (before after : Backend n KemSK × List Log) (previous next : P)
    (supported : (((publication, .ok (.None, current)), after), next) ∈ support
      (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete note coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential) writer
        originalContainers self initial).run before).run previous)) :
    configuration.views.peer current.known_ids = configuration.views.peer self.known_ids := by
  simp only [RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete,
    StateT.run, bind_apply, pure_apply, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨⟨result, stageAfter⟩, middlePlatform⟩, _called, ⟨word, finalPlatform⟩, installed, same⟩ := supported
  have wordEq := congrArg (fun output => output.1.1.2) same
  have platformEq := congrArg Prod.snd same
  dsimp only at wordEq platformEq installed
  rw [← wordEq, ← platformEq] at installed
  exact publication_none configuration self current result middlePlatform next installed



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem reserve_actual (note : Stage → Log) (known : PeerMap)
    (result : core.result.Result Unit platform.ReserveError × PeerMap)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : (.ok result, after) ∈ support
      (((implementation note configuration.view) (.inr (.inr (.inl known)))).run before)) :
    PeerReserve configuration.views known result := by
  have actual : ((.ok result, after.1), after.2) ∈ support
      (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential)
        writer configuration.view originalContainers (.inr (.inr (.inl known)))).run before.1).run before.2) :=
    (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported
  have projected : ((.ok result, after.1.1), after.2) ∈ support
      ((Prod.map id Prod.fst <$>
        (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note coins setup codec configuration.keyView
          configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential)
          writer configuration.view originalContainers (.inr (.inr (.inl known)))).run before.1).run before.2) := by
    rw [StateT.run_map, support_map]
    exact ⟨((.ok result, after.1), after.2), actual, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterBuildProgramStages.query_erase] at projected
  simp only [RegistrationNativePlatformPublicAdapterBuildSource.handler, StateT.run_lift,
    bind_pure_comp, StateT.run_map] at projected
  rw [configuration.peerReserve] at projected
  simp only [StateT.run_map, Functor.map_map, support_map] at projected
  obtain ⟨⟨reply, next⟩, called, same⟩ := projected
  have resultEq : reply = result := RustM.ok.inj (congrArg (fun value => value.1.1) same)
  rw [resultEq] at called
  exact configuration.peerFootprint known before.2 result next called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual normal None reply from the complete configured source Builder preserves the full peer map, including failures after a successful reservation and publication. -/
theorem program (note : Stage → Log) (self current : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (publication : Option Publication)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : ((publication, .ok (.None, current)), after) ∈ support
      ((simulateQ (implementation note configuration.view)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    configuration.views.peer current.known_ids = configuration.views.peer self.known_ids := by
  apply program_none (implementation note configuration.view) configuration.views
    (reserve_actual configuration credential note) _ self current token data publication before after supported
  intro selected initial published returned previous next called
  exact complete_none configuration credential note selected returned initial published previous.1 next.1 previous.2 next.2
    ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp called)

local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal active source Build retains its existing peer map on a normal public None result. -/
theorem active (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (none, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before)) :
    configuration.views.peer objects.server.known_ids = configuration.views.peer before.server.known_ids := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨publication, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (none, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (none, objects) at returned
    cases returned
  | ok word =>
    rcases word with ⟨optional, current⟩
    cases optional with
    | some response =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have impossible := congrArg Prod.fst returned
      change some _ = none at impossible
      cases impossible
    | none =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have serverEq : current = objects.server := congrArg (fun result => result.2.server) returned
      let owned := configuration.view.mldsa (platform.arcView before.server.identity).mldsa_identity
      have packed : ((publication, .ok (.None, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
            coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
            (RegistrationNativeMldsa.owned source owned) writer originalContainers RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage configuration.view)
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1)) := by
        change ((publication, .ok (.None, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
            (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage
              coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
              (RegistrationNativeMldsa.owned source owned) writer configuration.view originalContainers query))
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1))
        rw [← RegistrationNativePlatformPackedState.simulate_pack]
        exact (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
      have preserved := program configuration owned RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage
        before.server current token data publication ((before.backend.1, before.backend.2.2), before.backend.2.1)
        ((primitiveAfter, eventsAfter), platformAfter) packed
      rw [serverEq] at preserved
      exact preserved

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Missing, consumed, conversion-refused and actively refused real Build calls all retain the same source peer entries. -/
theorem operation (before : State) (handle : Nat) (payload : Option (Slice U8)) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (none, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    configuration.views.peer objects.server.known_ids = configuration.views.peer before.server.known_ids := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none =>
    simp only [selected, mem_support_pure_iff] at supported
    have serverEq := congrArg (fun result => result.2.server) (RustM.ok.inj (congrArg Prod.fst supported))
    rw [serverEq]
    rfl
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none =>
      simp only [converted, mem_support_pure_iff] at supported
      have serverEq := congrArg (fun result => result.2.server) (RustM.ok.inj (congrArg Prod.fst supported))
      rw [serverEq]
      rfl
    | some application =>
      rw [converted] at supported
      exact active configuration token (.Some application) (RegistrationNativePlatformPublicAdapterStore.move before handle)
        objects backend supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.operation
