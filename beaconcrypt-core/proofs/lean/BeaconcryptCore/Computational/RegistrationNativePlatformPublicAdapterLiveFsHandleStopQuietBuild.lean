-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBuildService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLayers
/-! Complete actual Build keeps its one-use take, application conversion, pin/hash/occupancy/reservation order and reached-state frontend commit. Every branch's no-disclosure fact is derived from its concrete source callbacks, independently of root-kind or source-state invariants. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}

/-- The original public-AD derivation only lifts its one actual shared hash callback. -/
theorem frontend_hash_quiet (pending : RegistrationBoundKeySchedule.PublicAd)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (state : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
      (fun request => StateT.lift (adHashH request)) pending).run frontend).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  split <;> try exact allQueriesSatisfy_pure _ _
  apply state_bind_quiet2
  · exact state_lift_quiet2 _ (ad_hash_quiet _)
  · intro _ _ _
    exact allQueriesSatisfy_pure _ _

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The exact frontend finish lifts the real service then commits only its returned control. -/
theorem frontend_finish_quiet (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (state : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
      (buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer)
      control reference initial).run frontend).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet2
  · exact state_lift_quiet2 _ (build_service_quiet cfg codec control reference initial)
  · intro _ _ _
    exact allQueriesSatisfy_pure _ _

/-- Actual occupancy handling retains original AD/hash, reserve and finish branches. -/
theorem frontend_occupancy_quiet (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (state : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
        (buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer))
      control lookup occupied).run frontend).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok outcome => cases outcome with
    | Err previous => exact allQueriesSatisfy_pure _ _
    | Ok pending =>
      apply state_bind_quiet2
      · exact frontend_hash_quiet pending
      · intro hashed current before
        cases hashed with
        | fail error => exact allQueriesSatisfy_pure _ _
        | div => exact allQueriesSatisfy_pure _ _
        | ok outcome => cases outcome with
          | Err previous => exact allQueriesSatisfy_pure _ _
          | Ok initial =>
            apply state_bind_quiet2
            · exact state_lift_quiet2 _ (platform_quiet cfg.reservePeer)
            · intro admitted current before
              cases admitted with
              | false => exact allQueriesSatisfy_pure _ _
              | true => exact frontend_finish_quiet cfg codec control lookup.ready.reference initial current before

/-- The actual saved-pin, lookup and preflight gates precede the real peer-presence callback. -/
theorem frontend_pin_quiet (control : pqxdh.ServerState)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (result : RustM (core.option.Option session.ServerAuthenticationPin))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (state : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
      (fun keyId => StateT.lift (worldWorkH (effectsH (.inr (.peerPresent keyId)))))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
        (buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer))
      control ready application result).run frontend).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok selectedPin => cases selectedPin with
    | none => exact allQueriesSatisfy_pure _ _
    | some pin =>
      dsimp only
      cases found : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
      | fail error => exact allQueriesSatisfy_pure _ _
      | div => exact allQueriesSatisfy_pure _ _
      | ok outcome => cases outcome with
        | Err previous => exact allQueriesSatisfy_pure _ _
        | Ok lookup =>
          dsimp only
          split
          · apply state_bind_quiet2
            · exact state_lift_quiet2 _ (world_quiet _ (effects_quiet _))
            · intro occupied current before
              exact frontend_occupancy_quiet cfg codec control lookup occupied current before
          · exact allQueriesSatisfy_pure _ _

/-- The complete original frontend preserves its fixed saved pin and actual local state. -/
theorem frontend_complete_quiet
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (state : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
      (platformWorkH cfg.reservePeer) (fun keyId => worldWorkH (effectsH (.inr (.peerPresent keyId))))
      (buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer)
      ready application).run frontend).run state).AllQueriesSatisfy NonReveal := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run]
  simp only [pinSelectionH, pure_bind]
  exact frontend_pin_quiet cfg codec frontend.control ready application (.ok (.Some frontend.pin)) frontend state

/-- Full actual Build keeps failed takes/application conversion and the reached-state frontend commit. -/
theorem build_quiet (handle : Nat) (application : Option (Slice U8)) (state : StateH n source P KemSK) :
    ((buildH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
      handle application).run state).AllQueriesSatisfy NonReveal := by
  apply frontend_lens_quiet
  intro frontend before
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  split
  · exact allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · exact frontend_complete_quiet cfg codec _ _ _ before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_hash_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_hash_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_finish_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_finish_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_occupancy_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_occupancy_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_pin_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_pin_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_complete_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_complete_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.build_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.build_quiet
