-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerBuild

/-! Actual Build frontend callback composition and its reached-state native owner/provider frame. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B E Encoded I : Type} {base : OracleSpec I}

private abbrev FrontendM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
    (StateT Bool (ServiceM n source P KemSK))

private def Keeps (work : FrontendM n source P KemSK A) : Prop :=
  ∀ frontend seen before result,
    result ∈ support ((((work.run frontend).run seen).run before)) →
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1

private theorem keepsPure (value : A) : Keeps (pure value : FrontendM n source P KemSK A) := by
  intro frontend seen before result supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, rfl⟩

private theorem keepsBind (work : FrontendM n source P KemSK A)
    (rest : A → FrontendM n source P KemSK B)
    (head : Keeps work) (tail : ∀ value, Keeps (rest value)) : Keeps (work >>= rest) := by
  intro frontend seen before result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨value, nextFrontend⟩, nextSeen⟩, middle⟩, queried, continued⟩ := supported
  have first := head frontend seen before (((value, nextFrontend), nextSeen), middle) queried
  have next := tail value nextFrontend nextSeen middle result continued
  exact ⟨next.1.trans first.1, next.2.trans first.2⟩

private theorem keepsLocal
    (work : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State →
      A × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    Keeps (fun frontend => pure (work frontend) : FrontendM n source P KemSK A) := by
  intro frontend seen before result supported
  simp only [StateT.run] at supported
  subst result
  exact ⟨rfl, rfl⟩

private theorem keepsLift (work : StateT Bool (ServiceM n source P KemSK) A)
    (frames : ∀ seen before result, result ∈ support ((work.run seen).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1) :
    Keeps (StateT.lift work : FrontendM n source P KemSK A) := by
  intro frontend seen before result supported
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact frames seen before actual queried

private theorem keepsService (work : ServiceM n source P KemSK A)
    (frames : ∀ before result, result ∈ support (work.run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1) :
    Keeps (StateT.lift (StateT.lift work) : FrontendM n source P KemSK A) := by
  apply keepsLift
  intro seen before result supported
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact frames before actual queried

private theorem keepsDerive
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontendM n source P KemSK))
    (hashFrames : ∀ request, Keeps (hash request))
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  split
  · exact keepsPure _
  · exact keepsPure _
  · apply keepsBind _ _ (hashFrames _)
    intro reply
    exact keepsPure _

private theorem keepsAfterOccupancy
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontendM n source P KemSK))
    (reserve : FrontendM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontendM n source P KemSK) Encoded)
    (hashFrames : ∀ request, Keeps (hash request)) (reserveFrame : Keeps reserve)
    (finishFrames : ∀ control reference initial, Keeps (finish control reference initial))
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      hash reserve finish control lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · exact keepsPure _
  · exact keepsPure _
  · exact keepsPure _
  · apply keepsBind _ _ (keepsDerive hash hashFrames _)
    intro hashed
    split
    · exact keepsPure _
    · exact keepsPure _
    · exact keepsPure _
    · apply keepsBind _ _ reserveFrame
      intro admitted
      cases admitted with
      | false => exact keepsPure _
      | true => exact finishFrames _ _ _

private theorem keepsAfterPin
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontendM n source P KemSK))
    (reserve : FrontendM n source P KemSK Bool) (present : U64 → FrontendM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontendM n source P KemSK) Encoded)
    (hashFrames : ∀ request, Keeps (hash request)) (reserveFrame : Keeps reserve)
    (presentFrames : ∀ keyId, Keeps (present keyId))
    (finishFrames : ∀ control reference initial, Keeps (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      hash reserve present finish control ready application result) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  split
  · exact keepsPure _
  · exact keepsPure _
  · exact keepsPure _
  · split
    · exact keepsPure _
    · exact keepsPure _
    · exact keepsPure _
    · split
      · apply keepsBind _ _ (presentFrames _)
        intro occupied
        exact keepsAfterOccupancy hash reserve finish hashFrames reserveFrame finishFrames control _ occupied
      · exact keepsPure _

private theorem keepsFinished
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (serviceFrames : ∀ control reference initial seen before result,
      result ∈ support (((service control reference initial).run seen).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  apply keepsBind _ _ (keepsLift _ (serviceFrames control reference initial))
  intro result
  exact keepsLocal (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result)

private theorem keepsComplete
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (hashFrames : ∀ request, Keeps (StateT.lift (hash request)))
    (pinFrames : ∀ value, Keeps (StateT.lift (pin value)))
    (reserveFrame : Keeps (StateT.lift reserve)) (presentFrames : ∀ keyId, Keeps (StateT.lift (present keyId)))
    (serviceFrames : ∀ control reference initial seen before result,
      result ∈ support (((service control reference initial).run seen).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      hash pin reserve present service ready application) := by
  intro frontend seen before result supported
  let work := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
    (fun request => StateT.lift (hash request)) (StateT.lift (pin frontend.pin))
    (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    frontend.control ready application
  change result ∈ support ((((work.run frontend).run seen).run before)) at supported
  have framed : Keeps work := by
    dsimp only [work, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete]
    apply keepsBind _ _ (pinFrames frontend.pin)
    intro current
    exact keepsAfterPin _ _ _ _ hashFrames reserveFrame presentFrames
      (keepsFinished service serviceFrames) frontend.control ready application current
  exact framed frontend seen before result supported

private theorem keepsBuild
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (hashFrames : ∀ request, Keeps (StateT.lift (hash request)))
    (pinFrames : ∀ value, Keeps (StateT.lift (pin value)))
    (reserveFrame : Keeps (StateT.lift reserve)) (presentFrames : ∀ keyId, Keeps (StateT.lift (present keyId)))
    (serviceFrames : ∀ control reference initial seen before result,
      result ∈ support (((service control reference initial).run seen).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (handle : Nat) (application : Option (Slice U8)) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application) := by
  intro frontend seen before result supported
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at supported
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle frontend with
  | mk ready current =>
    cases ready with
    | none =>
      simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some ready =>
      cases application with
      | none =>
        simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨rfl, rfl⟩
      | some application =>
        simp only [taken] at supported
        exact keepsComplete hash pin reserve present service hashFrames pinFrames reserveFrame presentFrames
          serviceFrames ready application current seen before result supported

private abbrev BuildResult := RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

/-- Every actual Build frontend callback internally retains native owners/provider through the reached frontend and refusal bit. -/
theorem build_frontend_owner_provider_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK)
    (supported : result ∈ support (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run frontend).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  change result ∈ support ((Build.frontend crypto decode allocation credential reservePeer helper writer handle application frontend).run before) at supported
  simp only [Build.frontend, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame : actual.2.1.1.beacons = before.1.1.beacons ∧ actual.2.1.2.1 = before.1.2.1 := by
    refine (keepsBuild _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ handle application) frontend false before actual queried
    · intro request
      apply keepsService
      intro entering returned returnedSupported
      change returned ∈ support ((do
        let digest ← responseHash (RegistrationInputs.hashBytes request)
        pure (.Some (RegistrationAuthenticationShared.digestArray digest) : RegistrationServerAdHash.DigestReply)).run entering) at returnedSupported
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at returnedSupported
      obtain ⟨hashed, hashedSupported, continued⟩ := returnedSupported
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst returned
      exact record_world_owner_provider_frame _ entering hashed hashedSupported
    · intro pin
      apply keepsService
      intro entering returned returnedSupported
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returnedSupported
      subst returned
      exact ⟨rfl, rfl⟩
    · exact keepsService _ (record_platform_owner_provider_frame reservePeer)
    · intro keyId
      apply keepsService
      intro entering returned returnedSupported
      exact record_world_owner_provider_frame _ entering returned returnedSupported
    · intro control reference initial seen entering returned returnedSupported
      change returned ∈ support (((fun outcome : Option BuildResult => match outcome with
        | none => (.div, true)
        | some reply => (reply, seen)) <$>
          Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
            credential writer control reference initial).run entering) at returnedSupported
      simp only [StateT.run_map, support_map] at returnedSupported
      obtain ⟨reached, reachedSupported, rfl⟩ := returnedSupported
      exact build_service_owner_provider_frame crypto decode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial
        entering reached reachedSupported
  exact frame

/-- The actual public Build merges the returned frontend into the actual reached Native and retains its owner/provider coordinates. -/
theorem build_owner_provider_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 :=
  frontend_owner_provider_program _
    (build_frontend_owner_provider_frame crypto decode allocation credential reservePeer helper writer handle application)
    before result supported

/-- Actual typed Build supplies its full frontend/body frame internally and retains the same reached owner range. -/
theorem typed_build_owner_handles [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have frame := build_owner_provider_frame cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application before.2 actual actualSupported
  simpa only [frame.1, frame.2] using held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_owner_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame]
