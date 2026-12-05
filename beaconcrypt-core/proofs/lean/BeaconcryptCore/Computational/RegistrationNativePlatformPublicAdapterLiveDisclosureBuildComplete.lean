-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildProgramStages
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBuildBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut
import BeaconcryptCore.Computational.RegistrationNativePlatformRawFrame
/-! A successful actual physical complete callback associates its earlier source first-record result, stateful publication and literal source installer in one execution. The whole callback's external and primitive states are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S A B : Type}
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before
private theorem bind_apply {m : Type → Type} [Monad m] {S A B : Type}
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {m : Type → Type} [Monad m] {S A : Type} (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage recorded)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitive : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable {n : Nat} {I KemSK E P Reader Response Log : Type} {base : OracleSpec I}
variable (coins : QueryImpl unifSpec (StateT P ProbComp))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
variable (original : ContainerOperations (RustT (StateT P ProbComp)))

/-- Actual complete success includes its own first-record source success and actual insertion setup; the inserted pending kernel is that very first-record kernel. -/
theorem physical (note : Stage → Log) (self : Server) (initial : registration.ServerInitialKdf)
    (publication : Publication) (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : Backend n KemSK × List Log) (previous next : P)
    (supported : (((publication, .ok (.Some response, current)), after), next) ∈ support
      (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete note coins setup codec view failure allocation helper erased sign writer
        original self initial).run before).run previous)) :
    letI : ContainerOperations (RustT (StateT P ProbComp)) := original
    ∃ published pending hashed recordAfter recordPlatform installPlatform,
      publication = .ok (.Ok published) ∧
      ((.ok (.Ok hashed), recordAfter), recordPlatform) ∈ support
        (((RegistrationNativePlatformPublicAdapterBuildRecord.firstRecord coins setup codec view failure allocation helper erased initial).run before.1).run previous) ∧
      peer.begin_peer_insert self.control published = .ok (.Ok pending) ∧
      pending.peer.ratchet = hashed.kernel ∧
      (.ok (.Some response, current), next) ∈ support
        (((AdapterPublicServerBuildBody.install (m := StateT P ProbComp) self pending).run).run installPlatform) := by
  let : ContainerOperations (RustT (StateT P ProbComp)) := original
  simp only [RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete,
    StateT.run, bind_apply, pure_apply, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨⟨result, stageAfter⟩, middlePlatform⟩, called, ⟨word, finalPlatform⟩, installed, same⟩ := supported
  simp only [Prod.mk.injEq] at same
  obtain ⟨⟨⟨publicationEq, wordEq⟩, _stageEq⟩, platformEq⟩ := same
  rw [← publicationEq, ← wordEq, ← platformEq] at installed
  rw [← publicationEq] at called
  obtain ⟨published, pending, publishedEq, began, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.publication_cut
      self publication response current middlePlatform next installed
  rw [publishedEq] at called
  let traced : QueryImpl RegistrationNativePlatformPublicAdapterBuildPublication.Spec
      (StateT (Backend n KemSK × List Log) (StateT P ProbComp)) := recorded
    (RegistrationNativePlatformPublicAdapterBuildPublication.handler coins setup codec view failure allocation helper erased sign writer)
    (fun query reply => (RegistrationNativePlatformPublicAdapterBuildStages.observation query reply).map note)
  have packed : (.ok (.Ok published), (stageAfter, middlePlatform)) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack (traced query))
        (RegistrationNativePlatformPublicAdapterBuildStages.code initial)).run (before, previous)) := by
    rw [← RegistrationNativePlatformPackedState.simulate_pack]
    change (.ok (.Ok published), (stageAfter, middlePlatform)) ∈ support
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (((simulateQ traced (RegistrationNativePlatformPublicAdapterBuildStages.code initial)).run before).run previous))
    rw [support_map]
    exact ⟨((.ok (.Ok published), stageAfter), middlePlatform), called, rfl⟩
  obtain ⟨hashed, first, firstCalled, _published, kernelEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut.first_record
      (fun query => RegistrationNativePlatformPackedState.pack (traced query)) initial published (before, previous)
      (stageAfter, middlePlatform) packed
  simp only [traced, RegistrationNativePlatformPackedState.pack, recorded, StateT.run,
    map_apply, Functor.map_map, RegistrationNativePlatformPublicAdapterBuildPublication.handler] at firstCalled
  rw [support_map] at firstCalled
  obtain ⟨⟨⟨recordReply, recordAfter⟩, recordPlatform⟩, recordCalled, returned⟩ := firstCalled
  have replyEq : recordReply = .ok (.Ok hashed) := congrArg Prod.fst returned
  rw [replyEq] at recordCalled
  obtain ⟨insertResult, insertRun, fields⟩ := PeerOwnership.peer_insert_begin_retains self.control published
  have sameInsert : insertResult = .Ok pending := RustM.ok.inj (insertRun.symm.trans began)
  rw [sameInsert] at fields
  exact ⟨published, pending, hashed, recordAfter, recordPlatform, middlePlatform, publishedEq,
    recordCalled, began, fields.2.2.2.1.trans kernelEq, installed⟩

/-- The actual complete callback internally joins its own first-record KDF trace to the exact pending installed kernel at the same consumed agreement root. -/
theorem rooted (note : Stage → Log) (self : Server) (initial : registration.ServerInitialKdf)
    (publication : Publication) (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : Backend n KemSK × List Log) (previous next : P)
    (supported : (((publication, .ok (.Some response, current)), after), next) ∈ support
      (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete note coins setup codec view failure allocation helper erased sign writer
        original self initial).run before).run previous))
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreed : agreement.ServerAgreement) (application : Slice U8)
    (began : RegistrationAd.ServerAdmission control pin availability agreed application initial) :
    letI : ContainerOperations (RustT (StateT P ProbComp)) := original
    ∃ published pending installPlatform, publication = .ok (.Ok published) ∧
      peer.begin_peer_insert self.control published = .ok (.Ok pending) ∧
      RawCtxSourceChainHandles.nativeKernel setup.source id <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server agreed.root = .ok pending.peer.ratchet ∧
      (.ok (.Some response, current), next) ∈ support
        (((AdapterPublicServerBuildBody.install (m := StateT P ProbComp) self pending).run).run installPlatform) := by
  let : ContainerOperations (RustT (StateT P ProbComp)) := original
  obtain ⟨published, pending, hashed, recordAfter, recordPlatform, installPlatform, publishedEq, recordCalled, insertBegan, kernelEq, installed⟩ :=
    physical coins setup codec view failure allocation helper erased sign writer original note self initial publication response current before after previous next supported
  have born := RegistrationNativePlatformPublicAdapterInitialPayloadBuildBirth.firstRecord
    coins setup codec view failure allocation helper erased initial hashed before.1 recordAfter previous recordPlatform recordCalled
    control pin availability agreed application began
  rw [← kernelEq] at born
  exact ⟨published, pending, installPlatform, publishedEq, insertBegan, born, installed⟩

variable {mlSource : RegistrationNativeMldsa.Source}
noncomputable def handler (note : Stage → Log) (materialView : AdapterPublicWrapperState.MaterialView mlSource KemSK) :
    QueryImpl RegistrationNativePlatformPublicAdapterBuildProgram.Spec
      (StateT ((Backend n KemSK × List Log) × P) ProbComp) :=
  fun query => RegistrationNativePlatformPackedState.pack
    (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note coins setup codec view failure allocation helper erased sign writer materialView original query)

/-- Every successful complete source Builder program internally derives the first-record origin of its actual pending inserted kernel at the very moved token root. -/
theorem program_rooted (note : Stage → Log) (materialView : AdapterPublicWrapperState.MaterialView mlSource KemSK)
    (self : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (publication : Option Publication) (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ (handler coins setup codec view failure allocation helper erased sign writer original note materialView)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    letI : ContainerOperations (RustT (StateT P ProbComp)) := original
    ∃ cut : RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.Cut
        (handler coins setup codec view failure allocation helper erased sign writer original note materialView)
        (RegistrationNativePlatformPublicAdapterBuildInitialScope.Allowed token self.control)
        publication response current self before after,
      ∃ published pending installPlatform, cut.published = .ok (.Ok published) ∧
        peer.begin_peer_insert cut.selected.control published = .ok (.Ok pending) ∧
        RawCtxSourceChainHandles.nativeKernel setup.source id <$>
          RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server token.registration.agreement.root = .ok pending.peer.ratchet ∧
        (.ok (.Some response, current), after.2) ∈ support
          (((AdapterPublicServerBuildBody.install (m := StateT P ProbComp) cut.selected pending).run).run installPlatform) := by
  let : ContainerOperations (RustT (StateT P ProbComp)) := original
  obtain ⟨cut⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.source_cut
    (handler coins setup codec view failure allocation helper erased sign writer original note materialView)
    publication response current self token data before after supported
  obtain ⟨pin, availability, application, began⟩ := cut.permitted.2
  have nested : (((cut.published, .ok (.Some response, current)), after.1), after.2) ∈ support
      (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete note coins setup codec view failure allocation helper erased sign writer
        original cut.selected cut.initial).run cut.middle.1).run cut.middle.2) :=
    (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp cut.called
  obtain ⟨published, pending, installPlatform, publicationEq, insertBegan, born, installed⟩ :=
    rooted coins setup codec view failure allocation helper erased sign writer original note cut.selected cut.initial
      cut.published response current cut.middle.1 after.1 cut.middle.2 after.2 nested
      self.control pin availability token.registration.agreement application began
  exact ⟨cut, published, pending, installPlatform, publicationEq, insertBegan, born, installed⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.physical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.rooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.rooted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.program_rooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.program_rooted
