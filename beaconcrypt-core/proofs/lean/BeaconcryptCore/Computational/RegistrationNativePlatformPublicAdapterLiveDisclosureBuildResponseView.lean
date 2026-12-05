-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuildCut
import BeaconcryptCore.Computational.RegistrationNativeServerContents
import BeaconcryptCore.Refinement.PeerOwnership
/-! Actual complete source response installation retains precisely the bytes of its own dynamic publication. Its decoded response is joined to the same reached first-record candidate and binding, rather than another equal-valued root or a caller-provided encoded view. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationServerRootCompiler (Local)
variable {n : Nat} {S P E I KemSK Encoded Reader Response : Type} {base : OracleSpec I}

private theorem install_encoded
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) (StateT S (StateT P ProbComp)))
    (control : pqxdh.ServerState) (published : registration.PublishedServerResponse Encoded)
    (completed : peer.PublishedPeer Encoded) (before after : S) (previous next : P)
    (supported : ((.ok (.Ok completed), after), next) ∈ support
      (((RegistrationNativePlatformServerCompletion.installWith capability control published).run before).run previous)) :
    completed.encoded = published.encoded := by
  obtain ⟨admission, began, retained⟩ := PeerOwnership.peer_insert_begin_retains control published
  unfold RegistrationNativePlatformServerCompletion.installWith at supported
  rw [began] at supported
  cases admission with
  | Err prior =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
  | Ok pending =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult,
      PeerOwnership.peer_insert_request, RegistrationNativePlatformServerCompletion.continueWith,
      PeerOwnership.peer_insert_parts, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨inserted, _called, returned⟩ := supported
    rw [PeerOwnership.publication_finish] at returned
    cases answer : inserted.1.1 with
    | false =>
      simp only [answer, Bool.false_eq_true, ite_false, StateT.run_pure, mem_support_pure_iff] at returned
      cases returned
    | true =>
      simp only [answer, ite_true, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
        RustM.ok.injEq, core.result.Result.Ok.injEq] at returned
      obtain ⟨⟨same, _state⟩, _platform⟩ := returned
      exact (congrArg peer.PublishedPeer.encoded same).trans retained.2.2.2.2.1

variable [primitive : AdapterSealPrimitive.Operations]
/-- Complete actual first-record/publication/install success supplies one decoded response with its same source candidate and binding. -/
theorem completion
    (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (control : pqxdh.ServerState) (initial : registration.ServerInitialKdf) (published : peer.PublishedPeer (alloc.vec.Vec U8))
    (before after : Local n) (previous next : P)
    (supported : ((.ok (.Ok published), after), next) ∈ support
      (((RegistrationNativePlatformSourceBuild.finishSource coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper
        (RegistrationNativePlatformConcreteSource.writer reserve) control initial).run before).run previous)) :
    ∃ hashed response, hashed.candidate = initial.candidate ∧ hashed.binding = initial.binding ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields hashed response ∧
      RegistrationNativePlatformConcreteSource.wire.encodeResponse response = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire (TranscriptAuthParts.absSlice published.encoded) =
        some (RegistrationNativeWire.responsePacket response) := by
  obtain ⟨hashed, current, platform, _recorded, ⟨trace⟩, continued⟩ := RegistrationNativePlatformSourceBuildCut.successful
    coins setup codec view failure allocation erased sign helper (RegistrationNativePlatformConcreteSource.writer reserve)
    control initial published before after previous next supported
  obtain ⟨binding, candidate, _contents⟩ := RegistrationNativeServerContents.path_contents initial hashed (RegistrationNativePlatformRecordTrace.Trace.path trace)
  simp only [RegistrationNativePlatformSourceBuildCut.afterRecord, StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨publication, publishedAt, installed⟩ := continued
  cases reply : publication.1.1 with
  | fail error | div =>
    simp only [reply, RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at installed
    cases installed
  | ok optional => cases optional with
    | Err prior =>
      simp only [reply, RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at installed
      cases installed
    | Ok pending =>
      have original : ((.ok (.Ok pending), publication.1.2), publication.2) ∈ support
          (((RegistrationNativePlatformServerPublication.program (RegistrationNativePlatformServerCompletion.outgoing coins sign)
            (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reserve)) hashed).run current).run platform) := by
        have same : ((.ok (.Ok pending), publication.1.2), publication.2) = publication := by rw [← reply]
        exact same.symm ▸ publishedAt
      obtain ⟨response, encoded, fields, decoded⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.source_program
        reserve (RegistrationNativePlatformServerCompletion.outgoing coins sign) hashed pending current publication.1.2 platform publication.2 original
      have bytes := install_encoded (RegistrationNativePlatformServerCompletion.capability coins) control pending published
        publication.1.2 after publication.2 next (by simpa only [reply, RegistrationNativePlatformServerCompletion.continueResult] using installed)
      exact ⟨hashed, response, candidate, binding, fields, by simpa only [← bytes] using encoded, by simpa only [← bytes] using decoded⟩

/-- Literal successful one-use source Build supplies its exact SDK cut and the decoded Response of that very initial-record candidate. -/
theorem build
    (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (encoded : alloc.vec.Vec U8)
    (before after : RegistrationServerFrontendCompiler.State n) (previous next : P)
    (supported : ((.ok (some (assigned, encoded)), after), next) ∈ support
      (((RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reservePeer sign helper
        (RegistrationNativePlatformConcreteSource.writer reserve) handle application).run before).run previous)) :
    ∃ cut : RegistrationNativePlatformSdkBuildCut.Cut
      (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
      (RegistrationNativePlatformCompletionSdk.nativePresent coins)
      (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper
        (RegistrationNativePlatformConcreteSource.writer reserve)) handle application assigned encoded before after previous next,
    ∃ hashed response, hashed.candidate = cut.initial.candidate ∧ hashed.binding = cut.initial.binding ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields hashed response ∧
      RegistrationNativePlatformConcreteSource.wire.encodeResponse response = .Some (TranscriptAuthParts.absSlice encoded) ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire (TranscriptAuthParts.absSlice encoded) =
        some (RegistrationNativeWire.responsePacket response) := by
  obtain ⟨cut⟩ := RegistrationNativePlatformSdkBuildCut.build
    (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
    (RegistrationNativePlatformCompletionSdk.nativePresent coins)
    (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
      (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper
      (RegistrationNativePlatformConcreteSource.writer reserve)) handle application assigned encoded before after previous next supported
  obtain ⟨hashed, response, candidate, binding, fields, written, decoded⟩ := completion coins setup codec view failure allocation erased sign helper reserve
    cut.current.control cut.initial cut.published cut.reserved.world cut.completed cut.reservePlatform next cut.finishCalled
  rw [cut.encodedExact] at written decoded
  exact ⟨cut, hashed, response, candidate, binding, fields, written, decoded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.completion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.build
