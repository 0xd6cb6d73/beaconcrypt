-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatScopes

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Lift the unchanged source callbacks through actual World attempt instrumentation. Original source-state support, replies and failure paths are preserved; role counters remain internal bookkeeping. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec EnvEffects Role)
variable {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}

/-- The actual restricted environment route under the proof-only physical-World monitor. -/
noncomputable def attemptEnv (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (EnvEffects n) (StateT (AttemptState n) ProbComp) :=
  fun query => attemptWorld setup codec route (.inr (.inl query))

/-- This is exactly the original environment embedding; the extra counters do not choose a different World route. -/
theorem attempt_env_world {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (EnvEffects n) Value) (before : AttemptState n) :
    (simulateQ (attemptEnv setup codec route) work).run before =
      (simulateQ (attemptWorld setup codec route) (simulateQ PqxdhRecordLiftInterface.effectLift work)).run before := by
  rw [← QueryImpl.simulateQ_compose]
  have same : attemptWorld (n := n) setup codec route ∘ₛ PqxdhRecordLiftInterface.effectLift (n := n) = attemptEnv (n := n) setup codec route := by
    funext query
    simp only [QueryImpl.compose, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, attemptEnv]
  rw [same]

/-- Every supported instrumented environment result retains an actual supported result of the same original free source program. No whole-execution certificate is assumed. -/
theorem attempt_env_support {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (EnvEffects n) Value) (before : AttemptState n) (result)
    (reached : result ∈ support ((simulateQ (attemptEnv setup codec route) work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset (attemptEnv setup codec route) work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

/-- A callback's internally derived footprint bounds its actual issued-request counter. -/
theorem attempt_env_count_bound {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (role : Role) (work : OracleComp (EnvEffects n) Value) (limit : Nat)
    (bound : work.IsQueryBoundP (HiddenEnv role) limit) (before : AttemptState n) (result)
    (reached : result ∈ support ((simulateQ (attemptEnv setup codec route) work).run before)) :
    result.2.counts role ≤ before.counts role + limit := by
  rw [attempt_env_world] at reached
  exact attempts_count_bound setup codec route role _ limit (effect_lift_attempt_bound role work limit bound) before result reached

/-- A no-install source prefix keeps the issued count literally unchanged, including all optional failures. -/
theorem attempt_env_count_free {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (role : Role) (work : OracleComp (EnvEffects n) Value)
    (bound : work.IsQueryBoundP (HiddenEnv role) 0) (before : AttemptState n) (result)
    (reached : result ∈ support ((simulateQ (attemptEnv setup codec route) work).run before)) :
    result.2.counts role = before.counts role := by
  rw [attempt_env_world] at reached
  exact attempts_count_free setup codec route role _ (effect_lift_attempt_bound role work 0 bound) before result reached

/-- Original callbacks are interpreted without changing their source-state carrier. -/
noncomputable def attemptSource {State Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : StateT State (OracleComp (EnvEffects n)) Value) : StateT State (StateT (AttemptState n) ProbComp) Value :=
  fun before => simulateQ (attemptEnv setup codec route) (work.run before)

/-- The exact returned source state and reply remain in the original free callback support. -/
theorem attempt_source_support {State Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : StateT State (OracleComp (EnvEffects n)) Value) (before : State) (world : AttemptState n) (result)
    (reached : result ∈ support (((attemptSource setup codec route work).run before).run world)) :
    result.1 ∈ support (work.run before) := attempt_env_support setup codec route (work.run before) world result reached


section FrontendBudget
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (Service)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
variable {Platform Encoded : Type}

private abbrev FrontM := StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
  (StateT Platform (OracleComp (EnvEffects n)))

private def FrontBudget {Value : Type} (role : Role) (limit : Nat) (work : FrontM (n := n) (Platform := Platform) Value) : Prop :=
  ∀ front platform, ((work.run front).run platform).IsQueryBoundP (HiddenEnv role) limit

private theorem front_pure_bound {Value : Type} (role : Role) (limit : Nat) (value : Value) :
    FrontBudget (n := n) (Platform := Platform) role limit (pure value) := by
  intro front platform
  simp only [StateT.run_pure]
  trivial

private theorem front_lift_bound {Value : Type} (role : Role) (limit : Nat)
    (work : StateT Platform (OracleComp (EnvEffects n)) Value)
    (bound : ∀ platform, (work.run platform).IsQueryBoundP (HiddenEnv role) limit) :
    FrontBudget role limit (StateT.lift work) := by
  intro front platform
  simpa only [StateT.run_lift, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff] using bound platform

private theorem front_bind_bound {Value Result : Type} (role : Role) (firstLimit laterLimit : Nat)
    (work : FrontM (n := n) (Platform := Platform) Value) (next : Value → FrontM (n := n) (Platform := Platform) Result)
    (first : FrontBudget role firstLimit work) (later : ∀ value, FrontBudget role laterLimit (next value)) :
    FrontBudget role (firstLimit + laterLimit) (work >>= next) := by
  intro front platform
  simp only [StateT.run_bind]
  exact isQueryBoundP_bind (first front platform) (fun middle _ => later middle.1.1 middle.1.2 middle.2)

private theorem front_zero_bind {Value Result : Type} (role : Role) (limit : Nat)
    (work : FrontM (n := n) (Platform := Platform) Value) (next : Value → FrontM (n := n) (Platform := Platform) Result)
    (first : FrontBudget role 0 work) (later : ∀ value, FrontBudget role limit (next value)) :
    FrontBudget role limit (work >>= next) := by
  simpa only [Nat.zero_add] using front_bind_bound role 0 limit work next first later

private theorem front_map_bound {Value Result : Type} (role : Role) (limit : Nat)
    (work : FrontM (n := n) (Platform := Platform) Value) (observe : Value → Result)
    (bound : FrontBudget role limit work) : FrontBudget role limit (observe <$> work) := by
  intro front platform
  simpa only [StateT.run_map, isQueryBoundP_map_iff] using bound front platform

private theorem front_derive_free (role : Role)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM (n := n) (Platform := Platform)))
    (free : ∀ request, FrontBudget role 0 (hash request)) (pending : RegistrationBoundKeySchedule.PublicAd) :
    FrontBudget role 0 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  split
  · exact front_pure_bound role 0 _
  · exact front_pure_bound role 0 _
  · exact front_zero_bind role 0 _ _ (free _) (fun _ => front_pure_bound role 0 _)

private theorem front_finished_bound (role : Role) (limit : Nat)
    (service : Service (StateT Platform (OracleComp (EnvEffects n))) Encoded)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (bound : ∀ platform, ((service control reference initial).run platform).IsQueryBoundP (HiddenEnv role) limit) :
    FrontBudget role limit (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service
      control reference initial) := by
  have commit : ∀ result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState), FrontBudget (n := n) (Platform := Platform) role 0
      (fun front => pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result front)) := by
    intro result front platform
    change (pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result front, platform) :
      OracleComp (EnvEffects n) _).IsQueryBoundP (HiddenEnv role) 0
    trivial
  simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished, Nat.add_zero] using
    front_bind_bound role limit 0 (StateT.lift (service control reference initial))
      (fun result front => pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result front))
      (front_lift_bound role limit _ bound) commit

private theorem lookup_ready (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (ready : Server)
    (application : Slice U8) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (success : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application = .ok (.Ok lookup)) :
    lookup.ready = ready := by
  cases next : pqxdh.server_next_key_id control with
  | fail error | div => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, next, bind_tc_fail,
      bind_tc_div, reduceCtorEq] at success
  | ok outcome =>
    cases outcome with
    | Err previous =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, next, bind_tc_ok] at success
      cases success
    | Ok keyId =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, next, bind_tc_ok] at success
      change RustM.ok (core.result.Result.Ok ⟨control, pin, ready, application, keyId⟩) =
        RustM.ok (core.result.Result.Ok lookup) at success
      injection success with same
      injection same with same
      exact congrArg RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup.ready same.symm

private theorem front_after_occupancy_bound (role : Role) (limit : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM (n := n) (Platform := Platform)))
    (reserve : FrontM (n := n) (Platform := Platform) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish
      (FrontM (n := n) (Platform := Platform)) Encoded)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) (hashFree : ∀ request, FrontBudget role 0 (hash request))
    (reserveFree : FrontBudget role 0 reserve)
    (finishBound : ∀ initial, FrontBudget role limit (finish control lookup.ready.reference initial)) :
    FrontBudget role limit (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      hash reserve finish control lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · exact front_pure_bound role limit _
  · exact front_pure_bound role limit _
  · exact front_pure_bound role limit _
  · apply front_zero_bind role limit _ _ (front_derive_free role hash hashFree _)
    intro hashed
    cases hashed with
    | fail error | div => exact front_pure_bound role limit _
    | ok derived =>
      cases derived with
      | Err previous => exact front_pure_bound role limit _
      | Ok initial =>
        apply front_zero_bind role limit _ _ reserveFree
        intro admitted
        cases admitted
        · exact front_pure_bound role limit _
        · exact finishBound initial


private theorem front_after_pin_bound (role : Role) (limit : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM (n := n) (Platform := Platform)))
    (reserve : FrontM (n := n) (Platform := Platform) Bool)
    (present : U64 → FrontM (n := n) (Platform := Platform) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish
      (FrontM (n := n) (Platform := Platform)) Encoded)
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (hashFree : ∀ request, FrontBudget role 0 (hash request)) (reserveFree : FrontBudget role 0 reserve)
    (presentFree : ∀ keyId, FrontBudget role 0 (present keyId))
    (finishBound : ∀ initial, FrontBudget role limit (finish control ready.reference initial)) :
    FrontBudget role limit (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      hash reserve present finish control ready application pin) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases pin with
  | fail error | div => exact front_pure_bound role limit _
  | ok pin =>
    cases pin with
    | none => exact front_pure_bound role limit _
    | some chosen =>
      dsimp only
      cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control chosen ready application with
      | fail error | div => exact front_pure_bound role limit _
      | ok outcome =>
        cases outcome with
        | Err previous => exact front_pure_bound role limit _
        | Ok lookup =>
          dsimp only
          split
          · apply front_zero_bind role limit _ _ (presentFree _)
            intro occupied
            apply front_after_occupancy_bound role limit hash reserve finish control lookup occupied hashFree reserveFree
            intro initial
            have same := lookup_ready control chosen ready application lookup began
            simpa only [same] using finishBound initial
          · exact front_pure_bound role limit _

/-- The complete original frontend has at most its one service allowance after zero-install hash/pin/reservation/occupancy callbacks. All Rust and refusal gates stay in the original order; the service receives exactly the supplied ready reference. -/
theorem frontend_complete_attempt_bound (role : Role) (limit : Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Platform (OracleComp (EnvEffects n))))
    (pin : session.ServerAuthenticationPin → StateT Platform (OracleComp (EnvEffects n))
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Platform (OracleComp (EnvEffects n)) Bool)
    (present : U64 → StateT Platform (OracleComp (EnvEffects n)) Bool)
    (service : Service (StateT Platform (OracleComp (EnvEffects n))) Encoded)
    (ready : Server) (application : Slice U8)
    (hashFree : ∀ request platform, ((hash request).run platform).IsQueryBoundP (HiddenEnv role) 0)
    (pinFree : ∀ selected platform, ((pin selected).run platform).IsQueryBoundP (HiddenEnv role) 0)
    (reserveFree : ∀ platform, (reserve.run platform).IsQueryBoundP (HiddenEnv role) 0)
    (presentFree : ∀ keyId platform, ((present keyId).run platform).IsQueryBoundP (HiddenEnv role) 0)
    (serviceBound : ∀ control initial platform, ((service control ready.reference initial).run platform).IsQueryBoundP
      (HiddenEnv role) limit)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (platform : Platform) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready
      application).run before).run platform).IsQueryBoundP (HiddenEnv role) limit := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run, StateT.run_bind]
  have leading := pinFree before.pin platform
  have later : ∀ middle ∈ support ((pin before.pin).run platform),
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) before.control ready application
          middle.1).run before).run middle.2).IsQueryBoundP (HiddenEnv role) limit := by
    intro middle _
    apply front_after_pin_bound role limit _ _ _ _ before.control ready application middle.1
      (fun request => front_lift_bound role 0 _ (hashFree request)) (front_lift_bound role 0 _ reserveFree)
      (fun keyId => front_lift_bound role 0 _ (presentFree keyId)) _ before middle.2
    intro initial
    exact front_finished_bound role limit service before.control ready.reference initial (serviceBound before.control initial)
  simpa only [Nat.zero_add] using isQueryBoundP_bind leading later

/-- The complete original Build spends only the allowance of its exact one-use taken token. Missing/consumed handles and cancelled application conversion issue no callback. -/
theorem frontend_build_attempt_bound (role : Role) (allowance : Server → Nat)
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Platform (OracleComp (EnvEffects n))))
    (pin : session.ServerAuthenticationPin → StateT Platform (OracleComp (EnvEffects n))
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Platform (OracleComp (EnvEffects n)) Bool)
    (present : U64 → StateT Platform (OracleComp (EnvEffects n)) Bool)
    (service : Service (StateT Platform (OracleComp (EnvEffects n))) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (hashFree : ∀ request platform, ((hash request).run platform).IsQueryBoundP (HiddenEnv role) 0)
    (pinFree : ∀ selected platform, ((pin selected).run platform).IsQueryBoundP (HiddenEnv role) 0)
    (reserveFree : ∀ platform, (reserve.run platform).IsQueryBoundP (HiddenEnv role) 0)
    (presentFree : ∀ keyId platform, ((present keyId).run platform).IsQueryBoundP (HiddenEnv role) 0)
    (serviceBound : ∀ ready control initial platform, ((service control ready.reference initial).run platform).IsQueryBoundP
      (HiddenEnv role) (allowance ready))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (platform : Platform) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle
      application).run before).run platform).IsQueryBoundP (HiddenEnv role)
        (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 with
          | none => 0 | some ready => allowance ready) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk token current =>
    cases token with
    | none => simp only [StateT.run_pure]; trivial
    | some ready =>
      cases application with
      | none => simp only [StateT.run_pure]; trivial
      | some bytes =>
        exact frontend_complete_attempt_bound role (allowance ready) hash pin reserve present service ready bytes hashFree pinFree
          reserveFree presentFree (serviceBound ready) current platform

end FrontendBudget

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_world

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_world includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptEnv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptEnv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_count_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_count_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_count_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_count_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_count_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_count_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_env_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_attempt_bound excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_attempt_bound excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptEnv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptEnv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptSource

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptSource includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptEnv]


namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec EnvEffects Role Slot)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open BeaconcryptCore.Refinement
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {P E ι KemSK : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]

private def serverAllowance (role : Role) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) : Nat :=
  if role = .server ∧ decide (ready.reference.word = RegistrationNativeSecretWord.Word.atom) then 1 else 0

omit primitive in
private theorem actual_hash_free (role : Role) (request : registration.HashRequest)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    ((StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv (n := n) request) :
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.M n P _).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv, StateT.run_lift, bind_pure_comp,
    isQueryBoundP_map_iff, HiddenEnv, hiddenAttempt]

/-- The complete actual hidden-mode World Build can issue one hidden Server request only when its exact taken token carries an atom. Every other role/reference branch has zero allowance, with all original failures retained. -/
theorem build_hidden_attempt_bound (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource) (view : RegistrationNativePlatformSourceSeal.KeyView)
    (failure : primitive.Error) (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup credential view failure allocation
      erased reservePeer helper writer hmac handle application).run before).IsQueryBoundP (HiddenEnv role)
      (if role = .server ∧ atomToken (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).1
        then 1 else 0) := by
  have scopedBuild := frontend_build_attempt_bound role (serverAllowance role)
    (fun request => StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request))
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve reservePeer)
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup.source view failure allocation erased
      helper (RegistrationNativeMldsa.owned mlSource credential) writer hmac before) handle application
    (actual_hash_free role) (fun selected platform => by simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin])
    (fun platform => by
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve, StateT.run,
        isQueryBoundP_map_iff] using coins_hidden_free role (reservePeer.run platform.2))
    (fun keyId platform => by
      simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present, StateT.run_lift, bind_pure_comp,
        isQueryBoundP_map_iff, HiddenEnv, hiddenAttempt])
    (fun ready control initial platform => by
      have bound := server_service_attempt_bound setup.source view failure allocation erased helper
        (RegistrationNativeMldsa.owned mlSource credential) writer
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) hmac before role control
        ready.reference initial platform
      apply bound.mono
      cases role with
      | server =>
        cases word : ready.reference.word with
        | atom => simp only [serverAllowance, word, decide_true, and_self, ite_true]; split <;> omega
        | literal value => simp [serverAllowance, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf, word]
      | beacon => simp [serverAllowance]) before.front (before.world.world.2, before.platform)
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_run, isQueryBoundP_map_iff]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front with
  | mk token current =>
    cases token with
    | none =>
      simpa only [taken, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take,
        atomToken, Option.any_none, Bool.false_eq_true, and_false, ite_false] using scopedBuild
    | some ready =>
      simpa only [taken, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take,
        atomToken, Option.any_some, serverAllowance] using scopedBuild


/-- The actual monitored hidden Build preserves its Server quota with its actual issued count. The local service footprint and consumed token fund the allowance internally. -/
theorem build_monitored_server_capacity {Reader Response : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (world : AttemptState n)
    (prior : ServerCapacity before (world.counts .server)) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup credential view failure allocation
        erased reservePeer helper writer hmac handle application)).run before).run world)) :
    ServerCapacity result.1.2 (result.2.counts .server) := by
  have actual := attempt_source_support setup codec route _ before world result reached
  have funded := server_capacity_build (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true)
    setup credential view failure allocation erased reservePeer helper writer hmac handle application before
    (world.counts .server) prior result.1 actual
  have scopedBuild := build_hidden_attempt_bound .server setup credential view failure allocation erased reservePeer helper writer
    hmac handle application before
  have counted := attempt_env_count_bound setup codec route .server _ _ scopedBuild world result reached
  apply server_capacity_mono _ _ _ funded
  simpa using counted

/-- Actual Build never spends the Beacon counter, including publication and Server-install refusal branches. -/
theorem build_monitored_beacon_count {Reader Response : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (world : AttemptState n) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup credential view failure allocation
        erased reservePeer helper writer hmac handle application)).run before).run world)) :
    result.2.counts .beacon = world.counts .beacon := by
  have scopedBuild := build_hidden_attempt_bound .beacon setup credential view failure allocation erased reservePeer helper writer
    hmac handle application before
  have free : ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup credential view failure allocation
        erased reservePeer helper writer hmac handle application).run before).IsQueryBoundP (HiddenEnv .beacon) 0 := by
    simpa using scopedBuild
  exact attempt_env_count_free setup codec route .beacon _ free world result reached


/-- Actual Build retains the complete provider and source owner roster, independently of hide mode or service outcome. This preserves the internally maintained owner-index alignment. -/
theorem build_roster_frame
    (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (result)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide
      setup credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    result.2.provider = before.provider ∧ result.2.beacons = before.beacons := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_run, support_map] at reached
  obtain ⟨inner, _, rfl⟩ := reached
  exact ⟨rfl, rfl⟩

/-- The actual monitored hidden Build also preserves the selected Beacon allowance: its source roster is unchanged and no Beacon attempt is issued. -/
theorem build_monitored_beacon_capacity {Reader Response : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (selected : Nat) (before : State n mlSource KemSK P) (world : AttemptState n)
    (prior : BeaconCapacity before.beacons selected (world.counts .beacon)) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup credential view failure allocation
        erased reservePeer helper writer hmac handle application)).run before).run world)) :
    BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) := by
  have actual := attempt_source_support setup codec route _ before world result reached
  have frame := build_roster_frame (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true)
    setup credential view failure allocation erased reservePeer helper writer hmac handle application before result.1 actual
  have counts := build_monitored_beacon_count setup codec route credential view failure allocation erased reservePeer helper writer
    hmac handle application before world result reached
  simpa only [frame.2, counts] using prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_hidden_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_hidden_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_hidden_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_attempt_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_server_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_server_capacity

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_server_capacity includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_build, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_hidden_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_count

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_count includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_hidden_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_roster_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_roster_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_roster_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_capacity

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_capacity includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_beacon_count, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_roster_frame]
