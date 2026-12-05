-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService

/-! The original one-use public Build frontend composes its actual pin, hash, reservation, occupancy and completed Server service. Private composition rules retain the original local control/refusal states and complete reached Native; all concrete callback floors are supplied internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E F A B : Type}

private def LowerSafe (work : StateT Bool (ServiceM n source P KemSK) A) : Prop :=
  ∀ seen before, ServerFloorH before.1.1 →
    ∀ result ∈ support ((work.run seen).run before), ServerFloorH result.2.1.1

private def Safe (work : StateT F (StateT Bool (ServiceM n source P KemSK)) A) : Prop :=
  ∀ front seen before, ServerFloorH before.1.1 →
    ∀ result ∈ support (((work.run front).run seen).run before), ServerFloorH result.2.1.1

private theorem safe_pure (value : A) : Safe (pure value : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before initial result reached
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact initial

private theorem safe_state (update : F → A × F) :
    Safe (fun front => pure (update front) : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before initial result reached
  simp only [StateT.run] at reached
  subst result
  exact initial

private theorem safe_bind (work : StateT F (StateT Bool (ServiceM n source P KemSK)) A)
    (next : A → StateT F (StateT Bool (ServiceM n source P KemSK)) B)
    (initialWork : Safe work) (continuedWork : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro front seen before initial result reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact continuedWork middle.1.1.1 middle.1.1.2 middle.1.2 middle.2
    (initialWork front seen before initial middle called) result continued

private theorem safe_lift (work : StateT Bool (ServiceM n source P KemSK) A) (body : LowerSafe work) :
    Safe (StateT.lift work : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before initial result reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, called, same⟩ := reached
  subst result
  exact body seen before initial middle called

private theorem lower_native (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1) :
    LowerSafe (StateT.lift work : StateT Bool (ServiceM n source P KemSK) A) := by
  intro seen before initial result reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, called, same⟩ := reached
  subst result
  exact body before initial middle called

open RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial (Hash)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply Finish)

private theorem derive_safe
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (hash request))
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
  | fail error =>
      simp only [requested]
      exact safe_pure _
  | div =>
      simp only [requested]
      exact safe_pure _
  | ok request =>
      simp only [requested]
      apply safe_bind _ _ (hashed request)
      intro reply
      exact safe_pure _

private theorem occupancy_safe
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (hash request))
    (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Safe reserve)
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) (alloc.vec.Vec U8))
    (finished : ∀ control reference initial, Safe (finish control reference initial))
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error => exact safe_pure _
  | div => exact safe_pure _
  | ok outcome =>
      cases outcome with
      | Err previous => exact safe_pure _
      | Ok pending =>
          apply safe_bind _ _ (derive_safe hash hashed pending)
          intro outcome
          cases outcome with
          | fail error => exact safe_pure _
          | div => exact safe_pure _
          | ok outcome =>
              cases outcome with
              | Err previous => exact safe_pure _
              | Ok initial =>
                  apply safe_bind _ _ reserved
                  intro admitted
                  cases admitted with
                  | false => exact safe_pure _
                  | true => exact finished _ _ _

private theorem pin_safe
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (hash request))
    (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Safe reserve)
    (present : U64 → StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (read : ∀ keyId, Safe (present keyId))
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) (alloc.vec.Vec U8))
    (finished : ∀ control reference initial, Safe (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result) := by
  cases result with
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
      exact safe_pure _
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
      exact safe_pure _
  | ok optional =>
      cases optional with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
          exact safe_pure _
      | some pin =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
          cases begun : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
          | fail error => exact safe_pure _
          | div => exact safe_pure _
          | ok outcome =>
              cases outcome with
              | Err previous => exact safe_pure _
              | Ok lookup =>
                  change Safe (if RegistrationServerSdkSource.preflight application lookup.keyId then do
                    let occupied ← present lookup.keyId
                    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
                      hash reserve finish control lookup occupied
                    else pure (.ok none))
                  split
                  · apply safe_bind _ _ (read lookup.keyId)
                    intro occupied
                    exact occupancy_safe hash hashed reserve reserved finish finished control lookup occupied
                  · exact safe_pure _

private theorem stage_safe
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (hash request))
    (pin : StateT F (StateT Bool (ServiceM n source P KemSK)) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : Safe pin) (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Safe reserve)
    (present : U64 → StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (read : ∀ keyId, Safe (present keyId))
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) (alloc.vec.Vec U8))
    (finished : ∀ control reference initial, Safe (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash pin reserve present finish control ready application) := by
  apply safe_bind _ _ pinned
  intro result
  exact pin_safe hash hashed reserve reserved present read finish finished control ready application result

private theorem finished_safe
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8))
    (completed : ∀ control reference initial, LowerSafe (service control reference initial))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  apply safe_bind _ _ (safe_lift _ (completed control reference initial))
  intro outcome
  exact safe_state (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit outcome)

private theorem front_complete_safe
    (hash : Hash (StateT Bool (ServiceM n source P KemSK))) (hashed : ∀ request, LowerSafe (hash request))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : ∀ value, LowerSafe (pin value))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (reserved : LowerSafe reserve)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool) (read : ∀ keyId, LowerSafe (present keyId))
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8))
    (completed : ∀ control reference initial, LowerSafe (service control reference initial))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application) := by
  intro front seen before initial result reached
  exact (stage_safe (fun request => StateT.lift (hash request)) (fun request => safe_lift _ (hashed request))
    (StateT.lift (pin front.pin)) (safe_lift _ (pinned front.pin))
    (StateT.lift reserve) (safe_lift _ reserved)
    (fun keyId => StateT.lift (present keyId)) (fun keyId => safe_lift _ (read keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    (finished_safe service completed) front.control ready application) front seen before initial result reached

private theorem front_build_safe
    (hash : Hash (StateT Bool (ServiceM n source P KemSK))) (hashed : ∀ request, LowerSafe (hash request))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : ∀ value, LowerSafe (pin value))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (reserved : LowerSafe reserve)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool) (read : ∀ keyId, LowerSafe (present keyId))
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8))
    (completed : ∀ control reference initial, LowerSafe (service control reference initial))
    (handle : Nat) (application : Option (Slice U8)) :
    Safe (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application) := by
  intro front seen before initial result reached
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front with
  | mk selected current =>
      cases selected with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, StateT.run, taken] at reached
          change result ∈ support (pure (((.ok none, current), seen), before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact initial
      | some ready =>
          cases application with
          | none =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, StateT.run, taken] at reached
              change result ∈ support (pure (((.ok none, current), seen), before) : OracleComp ServiceSpec _) at reached
              simp only [support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact initial
          | some application =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, StateT.run, taken] at reached
              exact front_complete_safe hash hashed pin pinned reserve reserved present read service completed
                ready application current seen before initial result reached

/-- The actual public Build frontend supplies every concrete boundary law internally and retains its original one-use state. -/
theorem frontend_floor (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK)
    (reached : result ∈ support (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run front).run before)) :
    ServerFloorH result.2.1.1 := by
  change result ∈ support (((do
    let finished ← ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      (m := StateT Bool (ServiceM n source P KemSK)) (Encoded := alloc.vec.Vec U8)
      _ _ _ _ _ handle application).run front).run false
    pure ((if finished.2 then none else some finished.1.1), finished.1.2)) :
      ServiceM n source P KemSK _).run before) at reached
  rw [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨finished, called, returned⟩ := reached
  have actualFloor : ServerFloorH finished.2.1.1 := by
    apply front_build_safe _ ?_ _ ?_ _ ?_ _ ?_ _ ?_ handle application front false before held finished called
    · intro request
      apply lower_native _ ?_
      intro state initial actual ran
      change actual ∈ support ((do
        let digest ← responseHash (RegistrationInputs.hashBytes request)
        pure (.Some (RegistrationAuthenticationShared.digestArray digest)) :
          ServiceM n source P KemSK RegistrationServerAdHash.DigestReply).run state) at ran
      simp only [StateT.run_bind, mem_support_bind_iff] at ran
      obtain ⟨digest, got, returned⟩ := ran
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst actual
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.response_hash _ state initial digest got
    · intro pin
      apply lower_native _ ?_
      intro state initial actual ran
      change actual ∈ support (pure (.ok (.Some pin), state) : OracleComp ServiceSpec _) at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact initial
    · apply lower_native _ ?_
      intro state initial actual ran
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform reservePeer state initial actual ran
    · intro keyId
      apply lower_native _ ?_
      intro state initial actual ran
      change actual ∈ support ((worldWork (effects (.inr (.peerPresent keyId)))).run state) at ran
      rw [world_work_run] at ran
      simp only [effects, capability, StateT.run, map_pure, support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact initial
    · intro control reference initial seen state held actual ran
      change actual ∈ support (((_ : _ → _) <$>
        Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial).run state) at ran
      rw [StateT.run_map, support_map] at ran
      obtain ⟨called, reachedService, rfl⟩ := ran
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService.service_floor
        crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
        credential writer control reference initial state held called reachedService
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact actualFloor

private theorem frontend_commit
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State (ServiceM n source P KemSK) A)
    (body : ∀ front before, ServerFloorH before.1.1 →
      ∀ result ∈ support ((work.run front).run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (initial : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((frontendWork work).run before)) : ServerFloorH result.2.1.1 := by
  simp only [frontendWork, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨entered, got, executed, ran, current, read, stored, put, returned⟩ := reached
  have enteredFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before initial entered got).2
  have executedFloor := body _ entered.2 enteredFloor executed ran
  have currentFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native executed.2 executedFloor current read).1
  have storedFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native
    ({current.1 with server := withFrontend current.1.server executed.1.2} : Native n source P)
    currentFloor current.2 stored put
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact storedFloor

/-- Complete actual public Build preserves the Server floor, including its same reached-state frontend merge and all original refusals. -/
theorem build_floor (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (reached : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    ServerFloorH result.2.1.1 := by
  unfold Build.build at reached
  apply frontend_commit _ ?_ before held result reached
  intro front state initial actual ran
  exact frontend_floor crypto decode allocation credential reservePeer helper writer handle application front state initial actual ran

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.frontend_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.frontend_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.frontend_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService.service_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.response_hash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.build_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.build_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.build_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.frontend_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native]
