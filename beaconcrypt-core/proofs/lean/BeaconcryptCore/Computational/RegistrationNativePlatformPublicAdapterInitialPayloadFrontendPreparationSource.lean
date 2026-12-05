-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore
/-! The complete literal frontend equals its executable preparation followed by the actual admitted material service. Every source failure, one-use take, repeated pin, preflight, occupancy, owned transcript hashing, reservation and final control update remains in the same free program. No caller service/effect equation is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource
open RegistrationNativePlatformServerFrontendProgram (Spec adHash pin present reserve service)
open RegistrationServerMaterialFrontend (State token)
open RegistrationServerReferenceRoot (Ready)
local notation "resume" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume

private theorem bind_apply {S V W : Type} {m : Type → Type} [Monad m]
    (work : StateT S m V) (next : V → StateT S m W) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {S V : Type} {m : Type → Type} [Monad m] (value : V) (before : S) :
    (pure value : StateT S m V) before = pure (value, before) := rfl
private theorem lift_apply {S V : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m V) (before : S) :
    (StateT.lift work : StateT S m V) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- Every original result/reservation branch is the exact corresponding prepared state followed by its actual source service. -/
theorem afterResult (control : pqxdh.ServerState) (message : RegistrationNativeRelatedFamily.Message)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState)) (before : State) :
    (RegistrationNativePlatformServerMaterialFrontend.afterResult reserve service control message action).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message action before >>= resume) := by
  cases action with
  | fail error => simp only [RegistrationNativePlatformServerMaterialFrontend.afterResult, StateT.run_pure,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, pure_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
  | div => simp only [RegistrationNativePlatformServerMaterialFrontend.afterResult, StateT.run_pure,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, pure_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
  | ok result => cases result with
    | Err previous => simp only [RegistrationNativePlatformServerMaterialFrontend.afterResult, StateT.run_pure,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, pure_bind,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
    | Ok initial =>
      simp only [RegistrationNativePlatformServerMaterialFrontend.afterResult, StateT.run_bind, StateT.run_lift,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult,
        bind_pure_comp, bind_map_left, bind_assoc]
      apply bind_congr
      intro admitted
      cases admitted <;> simp only [Bool.false_eq_true, ite_false, ite_true, StateT.run,
        bind_apply, pure_apply, lift_apply, pure_bind,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume, bind_pure_comp, Functor.map_map]

/-- The same actual occupancy reply selects the same source gate and preparation branch. -/
theorem afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (occupied : Bool) (before : State) :
    (RegistrationNativePlatformServerMaterialFrontend.afterOccupancy adHash reserve service control lookup message occupied).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control lookup message occupied before >>= resume) :=
by
  unfold RegistrationNativePlatformServerMaterialFrontend.afterOccupancy
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy
  cases lookup.resume occupied with
  | fail error | div => simp only [StateT.run_pure, pure_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
  | ok result =>
    cases result <;> simp only [StateT.run_pure, pure_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume,
      StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, bind_assoc]
    all_goals exact bind_congr (fun hashed => afterResult control message
      (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$> hashed) before)

/-- The exact repeated-pin and native admission tree is preserved before service resumption. -/
theorem afterPin (control : pqxdh.ServerState) (ready : Ready) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : State) :
    (RegistrationNativePlatformServerMaterialFrontend.afterPin adHash reserve present service control ready application current).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready application current before >>= resume) := by
  cases current with
  | fail error => simp only [RegistrationNativePlatformServerMaterialFrontend.afterPin, StateT.run,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, pure_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
  | div => simp only [RegistrationNativePlatformServerMaterialFrontend.afterPin, StateT.run,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, pure_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
  | ok answer => cases answer with
    | none => simp only [RegistrationNativePlatformServerMaterialFrontend.afterPin, StateT.run,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, pure_bind,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
    | some current =>
      unfold RegistrationNativePlatformServerMaterialFrontend.afterPin
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin
      dsimp! only
      cases peer.begin_completion_lookup control current (token ready) application with
      | fail error => simp only [StateT.run, pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
      | div => simp only [StateT.run, pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
      | ok answer => cases answer with
        | Err previous => simp only [StateT.run, pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
        | Ok lookup =>
          simp only [StateT.run]
          cases lookup.request with
          | fail error => simp only [pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
          | div => simp only [pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
          | ok keyId =>
            by_cases fits : RegistrationServerSdkSource.preflight application keyId = true
            · simp only [ite_eq_left fits, bind_assoc]
              apply bind_congr
              intro occupied
              exact afterOccupancy control lookup ready.reference occupied before
            · simp only [ite_eq_right fits, pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]

/-- Complete actual preparation retains the repeated pin query and all of its stateful source outcomes. -/
theorem complete (ready : Ready) (application : Slice U8) (before : State) :
    (RegistrationNativePlatformServerMaterialFrontend.complete adHash pin reserve present service ready application).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready application before >>= resume) := by
  simp only [RegistrationNativePlatformServerMaterialFrontend.complete, StateT.run,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete, bind_assoc]
  apply bind_congr
  intro current
  exact afterPin before.control ready application current before

/-- The whole actual five-leaf frontend is the constructed preparation followed by its literal original service/commit continuation. -/
theorem program_source (handle : Nat) (application : Option (Slice U8)) (before : State) :
    (RegistrationNativePlatformServerFrontendProgram.program handle application).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle application before >>= resume) := by
  unfold RegistrationNativePlatformServerFrontendProgram.program RegistrationNativePlatformServerMaterialFrontend.build
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare
  simp only [StateT.run]
  cases RegistrationServerMaterialFrontend.take handle before with
  | mk selected current => cases selected with
    | none => simp only [pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
    | some ready => cases application with
      | none => simp only [pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume]
      | some application => exact complete ready application current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.afterResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.afterResult
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.afterOccupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.afterOccupancy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.afterPin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.complete
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.program_source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource
