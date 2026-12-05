-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhaseSource

/-! Actual Build takes its server token before every callback. The returned local frontend retains exactly that taken token list through all failures and the control-only commit, and the actual public Build rejoins that list into its reached native state. -/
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
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B E Encoded : Type}

private abbrev FrontendM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
    (StateT Bool (ServiceM n source P KemSK))

private def Keeps (work : FrontendM n source P KemSK A) : Prop :=
  ∀ frontend seen before result,
    result ∈ support ((((work.run frontend).run seen).run before)) →
    result.1.1.2.sessions = frontend.sessions

private theorem keepsPure (value : A) : Keeps (pure value : FrontendM n source P KemSK A) := by
  intro frontend seen before result supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

private theorem keepsBind (work : FrontendM n source P KemSK A)
    (rest : A → FrontendM n source P KemSK B)
    (head : Keeps work) (tail : ∀ value, Keeps (rest value)) : Keeps (work >>= rest) := by
  intro frontend seen before result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨value, nextFrontend⟩, nextSeen⟩, middle⟩, queried, continued⟩ := supported
  exact (tail value nextFrontend nextSeen middle result continued).trans
    (head frontend seen before (((value, nextFrontend), nextSeen), middle) queried)

private theorem keepsLocal
    (work : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State →
      A × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (frames : ∀ frontend, (work frontend).2.sessions = frontend.sessions) :
    Keeps (fun frontend => pure (work frontend) : FrontendM n source P KemSK A) := by
  intro frontend seen before result supported
  simp only [StateT.run] at supported
  subst result
  exact frames frontend

private theorem keepsLift (work : StateT Bool (ServiceM n source P KemSK) A) :
    Keeps (StateT.lift work : FrontendM n source P KemSK A) := by
  intro frontend seen before result supported
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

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
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  apply keepsBind _ _ (keepsLift _)
  intro result
  apply keepsLocal (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result)
  intro frontend
  cases result with
  | fail error => rfl
  | div => rfl
  | ok reply => cases reply <;> rfl

private theorem keepsComplete
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (ready : Server) (application : Slice U8) :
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
    apply keepsBind _ _ (keepsLift _)
    intro current
    exact keepsAfterPin _ _ _ _ (fun _ => keepsLift _) (keepsLift _) (fun _ => keepsLift _)
      (keepsFinished service) frontend.control ready application current
  exact framed frontend seen before result supported

/-- Every original lifted callback runs after the actual take and cannot restore the local token list. -/
theorem frontend_build_taken_sessions
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (seen : Bool) (before : State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply Encoded ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × Bool) × State n source P KemSK))
    (supported : result ∈ support ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application).run frontend).run seen).run before)) :
    result.1.1.2.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle frontend).2.sessions := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at supported
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle frontend with
  | mk ready current =>
    cases ready with
    | none =>
      simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | some ready =>
      cases application with
      | none =>
        simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        rfl
      | some application =>
        simp only [taken] at supported
        exact keepsComplete hash pin reserve present service ready application current seen before result supported

/-- The actual Slot frontend uses those original lifted callbacks and returns the exact taken token list. -/
theorem build_frontend_taken_sessions (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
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
    result.1.2.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle frontend).2.sessions := by
  change result ∈ support ((Build.frontend crypto decode allocation credential reservePeer helper writer handle application frontend).run before) at supported
  simp only [Build.frontend, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact frontend_build_taken_sessions _ _ _ _ _ handle application frontend false before actual queried

private theorem take_sessions_eq {V W : Type} (handle : Nat)
    (left : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State V)
    (right : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State W)
    (same : left.sessions = right.sessions) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle left).2.sessions =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle right).2.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, same]
  split <;> simp only [same]

/-- Actual public Build rejoins precisely the taken local token list into its SAME reached native state. -/
theorem build_taken_sessions (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    result.2.1.1.server.sessions =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.1.1.server).2.sessions := by
  change result ∈ support ((frontendWork
    (Build.frontend crypto decode allocation credential reservePeer helper writer handle application)).run before) at supported
  rw [frontend_work_run] at supported
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame := build_frontend_taken_sessions crypto decode allocation credential reservePeer helper writer handle application
    (frontendPart (maskNative before.1.1).server) ((maskNative before.1.1, before.1.2), before.2) actual queried
  change actual.1.2.sessions = _
  exact frame.trans (take_sessions_eq handle _ _ rfl)

/-- Actual Build cannot restore any earlier explicitly spent server token, whatever its current reply. -/
theorem build_preserves_spent (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (spent : Nat) (wasSpent : before.1.1.server.sessions[spent]? = some none)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    result.2.1.1.server.sessions[spent]? = some none := by
  rw [build_taken_sessions crypto decode allocation credential reservePeer helper writer handle application before result supported]
  exact take_preserves_spent spent handle before.1.1.server wasSpent

/-- A token present at actual Build entrance is spent before callbacks and remains spent on every returned outcome. -/
theorem build_consumes_present (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (ready : Server) (present : before.1.1.server.sessions[handle]? = some (some ready))
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    result.2.1.1.server.sessions[handle]? = some none := by
  rw [build_taken_sessions crypto decode allocation credential reservePeer helper writer handle application before result supported]
  have bound : handle < before.1.1.server.sessions.length := List.getElem?_eq_some_iff.mp present |>.1
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, present]
  simp [bound]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_build_taken_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_build_taken_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_taken_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_taken_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_preserves_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_preserves_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_consumes_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_consumes_present

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_build_taken_sessions includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_taken_sessions includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_build_taken_sessions]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_frontend_taken_sessions]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_preserves_spent includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_spent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_consumes_present includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions]
