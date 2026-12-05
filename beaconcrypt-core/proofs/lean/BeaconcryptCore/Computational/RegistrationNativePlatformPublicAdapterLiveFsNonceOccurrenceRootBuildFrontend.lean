-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootBuild

/-! The literal Build frontend supplies root-state preservation from its actual hash, pin, occupancy, reservation and first-record callbacks. It keeps destructive take, cancellation, all Rust outcomes and the current reached native merge. The local root invariant is an internal induction fact, never a client condition. -/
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

private def Keeps (index : Nat) (work : FrontendM n source P KemSK A) : Prop :=
  ∀ frontend seen before, RootStateInvariant index before → ∀ result,
    result ∈ support ((((work.run frontend).run seen).run before)) →
    RootStateInvariant index result.2

private theorem keepsPure (index : Nat) (value : A) : Keeps index (pure value : FrontendM n source P KemSK A) := by
  intro frontend seen before held result supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact held

private theorem keepsBind (index : Nat) (work : FrontendM n source P KemSK A)
    (rest : A → FrontendM n source P KemSK B)
    (head : Keeps index work) (tail : ∀ value, Keeps index (rest value)) : Keeps index (work >>= rest) := by
  intro frontend seen before held result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨value, nextFrontend⟩, nextSeen⟩, middle⟩, queried, continued⟩ := supported
  have first := head frontend seen before held (((value, nextFrontend), nextSeen), middle) queried
  have next := tail value nextFrontend nextSeen middle first result continued
  exact next

private theorem keepsLocal (index : Nat)
    (work : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State →
      A × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    Keeps index (fun frontend => pure (work frontend) : FrontendM n source P KemSK A) := by
  intro frontend seen before held result supported
  simp only [StateT.run] at supported
  subst result
  exact held

private theorem keepsLift (index : Nat) (work : StateT Bool (ServiceM n source P KemSK) A)
    (frames : ∀ seen before, RootStateInvariant index before → ∀ result, result ∈ support ((work.run seen).run before) →
      RootStateInvariant index result.2) :
    Keeps index (StateT.lift work : FrontendM n source P KemSK A) := by
  intro frontend seen before held result supported
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact frames seen before held actual queried

private theorem keepsService (index : Nat) (work : ServiceM n source P KemSK A)
    (frames : ∀ before, RootStateInvariant index before → ∀ result, result ∈ support (work.run before) →
      RootStateInvariant index result.2) :
    Keeps index (StateT.lift (StateT.lift work) : FrontendM n source P KemSK A) := by
  apply keepsLift index
  intro seen before held result supported
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact frames before held actual queried

private theorem keepsDerive (index : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontendM n source P KemSK))
    (hashFrames : ∀ request, Keeps index (hash request))
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  split
  · exact keepsPure index _
  · exact keepsPure index _
  · apply keepsBind index _ _ (hashFrames _)
    intro reply
    exact keepsPure index _

private theorem keepsAfterOccupancy (index : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontendM n source P KemSK))
    (reserve : FrontendM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontendM n source P KemSK) Encoded)
    (hashFrames : ∀ request, Keeps index (hash request)) (reserveFrame : Keeps index reserve)
    (finishFrames : ∀ control reference initial, Keeps index (finish control reference initial))
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      hash reserve finish control lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · exact keepsPure index _
  · exact keepsPure index _
  · exact keepsPure index _
  · apply keepsBind index _ _ (keepsDerive index hash hashFrames _)
    intro hashed
    split
    · exact keepsPure index _
    · exact keepsPure index _
    · exact keepsPure index _
    · apply keepsBind index _ _ reserveFrame
      intro admitted
      cases admitted with
      | false => exact keepsPure index _
      | true => exact finishFrames _ _ _

private theorem keepsAfterPin (index : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontendM n source P KemSK))
    (reserve : FrontendM n source P KemSK Bool) (present : U64 → FrontendM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontendM n source P KemSK) Encoded)
    (hashFrames : ∀ request, Keeps index (hash request)) (reserveFrame : Keeps index reserve)
    (presentFrames : ∀ keyId, Keeps index (present keyId))
    (finishFrames : ∀ control reference initial, Keeps index (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      hash reserve present finish control ready application result) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  split
  · exact keepsPure index _
  · exact keepsPure index _
  · exact keepsPure index _
  · split
    · exact keepsPure index _
    · exact keepsPure index _
    · exact keepsPure index _
    · split
      · apply keepsBind index _ _ (presentFrames _)
        intro occupied
        exact keepsAfterOccupancy index hash reserve finish hashFrames reserveFrame finishFrames control _ occupied
      · exact keepsPure index _

private theorem keepsFinished (index : Nat)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (serviceFrames : ∀ control reference initial seen before, RootStateInvariant index before → ∀ result,
      result ∈ support (((service control reference initial).run seen).run before) →
      RootStateInvariant index result.2)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  apply keepsBind index _ _ (keepsLift index _ (serviceFrames control reference initial))
  intro result
  exact keepsLocal index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result)

private theorem keepsComplete (index : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (hashFrames : ∀ request, Keeps index (StateT.lift (hash request)))
    (pinFrames : ∀ value, Keeps index (StateT.lift (pin value)))
    (reserveFrame : Keeps index (StateT.lift reserve)) (presentFrames : ∀ keyId, Keeps index (StateT.lift (present keyId)))
    (serviceFrames : ∀ control reference initial seen before, RootStateInvariant index before → ∀ result,
      result ∈ support (((service control reference initial).run seen).run before) →
      RootStateInvariant index result.2)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      hash pin reserve present service ready application) := by
  intro frontend seen before held result supported
  let work := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
    (fun request => StateT.lift (hash request)) (StateT.lift (pin frontend.pin))
    (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    frontend.control ready application
  change result ∈ support ((((work.run frontend).run seen).run before)) at supported
  have framed : Keeps index work := by
    dsimp only [work, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete]
    apply keepsBind index _ _ (pinFrames frontend.pin)
    intro current
    exact keepsAfterPin index _ _ _ _ hashFrames reserveFrame presentFrames
      (keepsFinished index service serviceFrames) frontend.control ready application current
  exact framed frontend seen before held result supported

private theorem keepsBuild (index : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (hashFrames : ∀ request, Keeps index (StateT.lift (hash request)))
    (pinFrames : ∀ value, Keeps index (StateT.lift (pin value)))
    (reserveFrame : Keeps index (StateT.lift reserve)) (presentFrames : ∀ keyId, Keeps index (StateT.lift (present keyId)))
    (serviceFrames : ∀ control reference initial seen before, RootStateInvariant index before → ∀ result,
      result ∈ support (((service control reference initial).run seen).run before) →
      RootStateInvariant index result.2)
    (handle : Nat) (application : Option (Slice U8)) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application) := by
  intro frontend seen before held result supported
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at supported
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle frontend with
  | mk ready current =>
    cases ready with
    | none =>
      simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | some ready =>
      cases application with
      | none =>
        simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
      | some application =>
        simp only [taken] at supported
        exact keepsComplete index hash pin reserve present service hashFrames pinFrames reserveFrame presentFrames
          serviceFrames ready application current seen before held result supported

private abbrev BuildResult := RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

/-- Every actual Build frontend callback internally retains native root state through the reached frontend and refusal bit. -/
theorem build_frontend_root_state_invariant (index : Nat) (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK)
    (supported : result ∈ support (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run frontend).run before)) :
    RootStateInvariant index result.2 := by
  change result ∈ support ((Build.frontend crypto decode allocation credential reservePeer helper writer handle application frontend).run before) at supported
  simp only [Build.frontend, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame : RootStateInvariant index actual.2 := by
    refine (keepsBuild index _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ handle application) frontend false before held actual queried
    · intro request
      apply keepsService index
      intro entering prior returned returnedSupported
      change returned ∈ support ((do
        let digest ← responseHash (RegistrationInputs.hashBytes request)
        pure (.Some (RegistrationAuthenticationShared.digestArray digest) : RegistrationServerAdHash.DigestReply)).run entering) at returnedSupported
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at returnedSupported
      obtain ⟨hashed, hashedSupported, continued⟩ := returnedSupported
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst returned
      exact world_root_state_invariant index _ entering prior hashed hashedSupported
    · intro pin
      apply keepsService index
      intro entering prior returned returnedSupported
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returnedSupported
      subst returned
      exact prior
    · exact keepsService index _ (fun entering prior returned queried => platform_root_state_invariant index reservePeer entering prior returned queried)
    · intro keyId
      apply keepsService index
      intro entering prior returned returnedSupported
      exact world_root_state_invariant index _ entering prior returned returnedSupported
    · intro control reference initial seen entering prior returned returnedSupported
      change returned ∈ support (((fun outcome : Option BuildResult => match outcome with
        | none => (.div, true)
        | some reply => (reply, seen)) <$>
          Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
            credential writer control reference initial).run entering) at returnedSupported
      simp only [StateT.run_map, support_map] at returnedSupported
      obtain ⟨reached, reachedSupported, rfl⟩ := returnedSupported
      exact build_service_root_state_invariant index crypto decode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial
        entering prior reached reachedSupported
  exact frame

/-- The actual public Build merges the returned frontend into the actual reached Native and retains its root state. -/
theorem build_root_state_invariant (index : Nat) (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    RootStateInvariant index result.2 :=
  frontend_root_state_program index _
    (build_frontend_root_state_invariant index crypto decode allocation credential reservePeer helper writer handle application)
    before held result supported

/-- Actual typed Build internally closes its frontend callbacks while retaining the SAME complete observations and root state. -/
theorem typed_build_root_state_invariant [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact build_root_state_invariant rootIndex cfg.setup.source
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application before.2 held actual actualSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_service_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_root_state_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_build_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_root_state_invariant]
