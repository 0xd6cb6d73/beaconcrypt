-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService

/-! The original one-use public Build frontend composes its actual pin, hash, reservation, occupancy and completed Server service. Private composition rules retain the original local control/refusal states and complete reached Native; all concrete callback preservation facts are supplied internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (ExistingKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E F A B : Type}
variable {referenceNative : Native n source P}

private def Holds (native : Native n source P) : Prop :=
  native.roots = referenceNative.roots ∧ ExistingKernels native referenceNative

private theorem holds_same (after before : Native n source P) (same : SameKernels after before)
    (held : Holds (referenceNative := referenceNative) before) : Holds (referenceNative := referenceNative) after :=
  ⟨same.1.trans held.1,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans _ _ _
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same _ _ same) held.2⟩

private theorem get_native (before : State n source P KemSK) (held : Holds (referenceNative := referenceNative) before.1.1)
    (result : Native n source P × State n source P KemSK) (reached : result ∈ support (getNative.run before)) :
    Holds (referenceNative := referenceNative) result.1 ∧ Holds (referenceNative := referenceNative) result.2.1.1 := by
  rw [get_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨held, held⟩

private theorem put_native (native : Native n source P) (held : Holds (referenceNative := referenceNative) native)
    (before : State n source P KemSK) (result : Unit × State n source P KemSK)
    (reached : result ∈ support ((putNative native).run before)) : Holds (referenceNative := referenceNative) result.2.1.1 := by
  rw [put_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held


private def LowerSafe (work : StateT Bool (ServiceM n source P KemSK) A) : Prop :=
  ∀ seen before, Holds (referenceNative := referenceNative) before.1.1 →
    ∀ result ∈ support ((work.run seen).run before), Holds (referenceNative := referenceNative) result.2.1.1

private def Safe (work : StateT F (StateT Bool (ServiceM n source P KemSK)) A) : Prop :=
  ∀ front seen before, Holds (referenceNative := referenceNative) before.1.1 →
    ∀ result ∈ support (((work.run front).run seen).run before), Holds (referenceNative := referenceNative) result.2.1.1

private theorem safe_pure (value : A) : Safe (referenceNative := referenceNative) (pure value : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before initial result reached
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact initial

private theorem safe_state (update : F → A × F) :
    Safe (referenceNative := referenceNative) (fun front => pure (update front) : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before initial result reached
  simp only [StateT.run] at reached
  subst result
  exact initial

private theorem safe_bind (work : StateT F (StateT Bool (ServiceM n source P KemSK)) A)
    (next : A → StateT F (StateT Bool (ServiceM n source P KemSK)) B)
    (initialWork : Safe (referenceNative := referenceNative) work) (continuedWork : ∀ value, Safe (referenceNative := referenceNative) (next value)) : Safe (referenceNative := referenceNative) (work >>= next) := by
  intro front seen before initial result reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact continuedWork middle.1.1.1 middle.1.1.2 middle.1.2 middle.2
    (initialWork front seen before initial middle called) result continued

private theorem safe_lift (work : StateT Bool (ServiceM n source P KemSK) A) (body : LowerSafe (referenceNative := referenceNative) work) :
    Safe (referenceNative := referenceNative) (StateT.lift work : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before initial result reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, called, same⟩ := reached
  subst result
  exact body seen before initial middle called

private theorem lower_native (work : ServiceM n source P KemSK A)
    (body : ∀ before, Holds (referenceNative := referenceNative) before.1.1 →
      ∀ result ∈ support (work.run before), Holds (referenceNative := referenceNative) result.2.1.1) :
    LowerSafe (referenceNative := referenceNative) (StateT.lift work : StateT Bool (ServiceM n source P KemSK) A) := by
  intro seen before initial result reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, called, same⟩ := reached
  subst result
  exact body before initial middle called

open RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial (Hash)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply Finish)

private theorem derive_safe
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (referenceNative := referenceNative) (hash request))
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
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
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (referenceNative := referenceNative) (hash request))
    (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Safe (referenceNative := referenceNative) reserve)
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) (alloc.vec.Vec U8))
    (finished : ∀ control reference initial, Safe (referenceNative := referenceNative) (finish control reference initial))
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied) := by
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
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (referenceNative := referenceNative) (hash request))
    (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Safe (referenceNative := referenceNative) reserve)
    (present : U64 → StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (read : ∀ keyId, Safe (referenceNative := referenceNative) (present keyId))
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) (alloc.vec.Vec U8))
    (finished : ∀ control reference initial, Safe (referenceNative := referenceNative) (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result) := by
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
                  change Safe (referenceNative := referenceNative) (if RegistrationServerSdkSource.preflight application lookup.keyId then do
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
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Safe (referenceNative := referenceNative) (hash request))
    (pin : StateT F (StateT Bool (ServiceM n source P KemSK)) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : Safe (referenceNative := referenceNative) pin) (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Safe (referenceNative := referenceNative) reserve)
    (present : U64 → StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (read : ∀ keyId, Safe (referenceNative := referenceNative) (present keyId))
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) (alloc.vec.Vec U8))
    (finished : ∀ control reference initial, Safe (referenceNative := referenceNative) (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash pin reserve present finish control ready application) := by
  apply safe_bind _ _ pinned
  intro result
  exact pin_safe hash hashed reserve reserved present read finish finished control ready application result

private theorem finished_safe
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8))
    (completed : ∀ control reference initial, LowerSafe (referenceNative := referenceNative) (service control reference initial))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  apply safe_bind _ _ (safe_lift _ (completed control reference initial))
  intro outcome
  exact safe_state (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit outcome)

private theorem front_complete_safe
    (hash : Hash (StateT Bool (ServiceM n source P KemSK))) (hashed : ∀ request, LowerSafe (referenceNative := referenceNative) (hash request))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : ∀ value, LowerSafe (referenceNative := referenceNative) (pin value))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (reserved : LowerSafe (referenceNative := referenceNative) reserve)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool) (read : ∀ keyId, LowerSafe (referenceNative := referenceNative) (present keyId))
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8))
    (completed : ∀ control reference initial, LowerSafe (referenceNative := referenceNative) (service control reference initial))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application) := by
  intro front seen before initial result reached
  exact (stage_safe (fun request => StateT.lift (hash request)) (fun request => safe_lift _ (hashed request))
    (StateT.lift (pin front.pin)) (safe_lift _ (pinned front.pin))
    (StateT.lift reserve) (safe_lift _ reserved)
    (fun keyId => StateT.lift (present keyId)) (fun keyId => safe_lift _ (read keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    (finished_safe service completed) front.control ready application) front seen before initial result reached

private theorem front_build_safe
    (hash : Hash (StateT Bool (ServiceM n source P KemSK))) (hashed : ∀ request, LowerSafe (referenceNative := referenceNative) (hash request))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : ∀ value, LowerSafe (referenceNative := referenceNative) (pin value))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (reserved : LowerSafe (referenceNative := referenceNative) reserve)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool) (read : ∀ keyId, LowerSafe (referenceNative := referenceNative) (present keyId))
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8))
    (completed : ∀ control reference initial, LowerSafe (referenceNative := referenceNative) (service control reference initial))
    (handle : Nat) (application : Option (Slice U8)) :
    Safe (referenceNative := referenceNative) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application) := by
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
private theorem frontend_preserves (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (held : Holds (referenceNative := referenceNative) before.1.1)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK)
    (reached : result ∈ support (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run front).run before)) :
    Holds (referenceNative := referenceNative) result.2.1.1 := by
  change result ∈ support (((do
    let finished ← ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      (m := StateT Bool (ServiceM n source P KemSK)) (Encoded := alloc.vec.Vec U8)
      _ _ _ _ _ handle application).run front).run false
    pure ((if finished.2 then none else some finished.1.1), finished.1.2)) :
      ServiceM n source P KemSK _).run before) at reached
  rw [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨finished, called, returned⟩ := reached
  have actualFields : Holds (referenceNative := referenceNative) finished.2.1.1 := by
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
      exact holds_same _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.response_hash _ state
        ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ digest got) initial
    · intro pin
      apply lower_native _ ?_
      intro state initial actual ran
      change actual ∈ support (pure (.ok (.Some pin), state) : OracleComp ServiceSpec _) at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact initial
    · apply lower_native _ ?_
      intro state initial actual ran
      exact holds_same _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform reservePeer state
        ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ actual ran) initial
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
      have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields
        crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
        credential writer control reference initial state called reachedService
      exact ⟨fields.1.trans held.1,
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans _ _ _ fields.2.1 held.2⟩
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact actualFields

private theorem frontend_commit
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State (ServiceM n source P KemSK) A)
    (body : ∀ front before, Holds (referenceNative := referenceNative) before.1.1 →
      ∀ result ∈ support ((work.run front).run before), Holds (referenceNative := referenceNative) result.2.1.1)
    (before : State n source P KemSK) (initial : Holds (referenceNative := referenceNative) before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((frontendWork work).run before)) : Holds (referenceNative := referenceNative) result.2.1.1 := by
  simp only [frontendWork, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨entered, got, executed, ran, current, read, stored, put, returned⟩ := reached
  have enteredFields := (get_native before initial entered got).2
  have executedFields := body _ entered.2 enteredFields executed ran
  have currentFields := (get_native executed.2 executedFields current read).1
  have storedFields := put_native
    ({current.1 with server := withFrontend current.1.server executed.1.2} : Native n source P)
    currentFields current.2 stored put
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact storedFields

/-- Complete actual public Build preserves every previously installed kernel, including its same reached-state frontend merge and all original refusals. -/
private theorem build_preserves (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : State n source P KemSK) (held : Holds (referenceNative := referenceNative) before.1.1)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (reached : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    Holds (referenceNative := referenceNative) result.2.1.1 := by
  unfold Build.build at reached
  apply frontend_commit _ ?_ before held result reached
  intro front state initial actual ran
  exact frontend_preserves crypto decode allocation credential reservePeer helper writer handle application front state initial actual ran

/-- Complete actual Build preserves native roots and every previously installed root-aligned kernel, including missing tokens and all original failure outcomes. -/
theorem build_fields (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : State n source P KemSK)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (reached : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ ExistingKernels result.2.1.1 before.1.1 := by
  apply build_preserves crypto decode allocation credential reservePeer helper writer handle application before ?_ result reached
  refine ⟨rfl, ?_⟩
  intro owner current present
  exact ⟨current, present, fun _ aligned => aligned⟩

/-- The original public AD derivation preserves native tables whenever its actual local hash callback does, retaining all Rust request and resume outcomes. -/
theorem derive_fields
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK))))
    (hashed : ∀ request front seen before result,
      result ∈ support (((hash request).run front).run seen |>.run before) →
        SameKernels result.2.1.1 before.1.1)
    (pending : RegistrationBoundKeySchedule.PublicAd) (front : F) (seen : Bool)
    (before : State n source P KemSK)
    (result : ((RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) × F) × Bool) × State n source P KemSK)
    (reached : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending).run front).run seen |>.run before)) :
    SameKernels result.2.1.1 before.1.1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive at reached
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
  | fail error =>
      simp only [requested, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩
  | div =>
      simp only [requested, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩
  | ok request =>
      simp only [requested, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, returned⟩ := reached
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      exact hashed request front seen before middle called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.build_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.build_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.derive_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.derive_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.build_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.response_hash]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.derive_fields includes [
  mem_support_bind_iff]
