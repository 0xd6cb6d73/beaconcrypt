-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallServiceFrame
/-! The unchanged root-reference completion frontend commutes with a common callback interpreter. Its token-local state, all admission branches and final control commit are retained through that interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
section FrontendMap
variable {left right : Type → Type} [Monad left] [LawfulMonad left] [Monad right] [LawfulMonad right]
variable {F : ∀ {Value : Type}, left Value → right Value}
variable (hom : Cslib.IsMonadHom left right F)
include hom
omit [LawfulMonad left] [LawfulMonad right] in
private theorem derive_map (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash left)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    F (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive (fun request => F (hash request)) pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
  | fail error | div => exact hom.map_pure _
  | ok request =>
      rw [hom.map_bind]
      apply bind_congr
      intro reply
      exact hom.map_pure _

variable {Encoded : Type}
variable (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash left)
variable (reserve : left Bool)
variable (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish left Encoded)
omit [LawfulMonad left] [LawfulMonad right] in
private theorem occupancy_map (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    F (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
        (fun request => F (hash request)) (F reserve) (fun control ref initial => F (finish control ref initial)) control lookup occupied := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div => exact hom.map_pure _
  | ok value => cases value with
    | Err previous => exact hom.map_pure _
    | Ok pending =>
        rw [hom.map_bind, derive_map hom]
        apply bind_congr
        intro hashed
        cases hashed with
        | fail error | div => exact hom.map_pure _
        | ok value => cases value with
          | Err previous => exact hom.map_pure _
          | Ok initial =>
              rw [hom.map_bind]
              apply bind_congr
              intro admitted
              cases admitted with
              | true => rfl
              | false => exact hom.map_pure _

omit [LawfulMonad left] [LawfulMonad right] in
private theorem pin_map (present : U64 → left Bool) (control : pqxdh.ServerState)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    F (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => F (hash request)) (F reserve) (fun key => F (present key))
        (fun control ref initial => F (finish control ref initial)) control ready application result := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error | div => exact hom.map_pure _
  | ok value => cases value with
    | none => exact hom.map_pure _
    | some pin =>
        dsimp only
        cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
        | fail error | div => exact hom.map_pure _
        | ok value => cases value with
          | Err previous => exact hom.map_pure _
          | Ok lookup =>
              dsimp only
              split
              · rw [hom.map_bind]
                apply bind_congr
                intro occupied
                exact occupancy_map hom hash reserve finish control lookup occupied
              · exact hom.map_pure _

omit [LawfulMonad left] [LawfulMonad right] in
private theorem stage_map
    (pin : left (RustM (core.option.Option session.ServerAuthenticationPin)))
    (present : U64 → left Bool) (control : pqxdh.ServerState)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    F (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash pin reserve present finish control ready application) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
        (fun request => F (hash request)) (F pin) (F reserve) (fun key => F (present key))
        (fun control ref initial => F (finish control ref initial)) control ready application := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
  rw [hom.map_bind]
  apply bind_congr
  intro current
  exact pin_map hom hash reserve finish present control ready application current

private def frontMap {S Value : Type} (work : StateT S left Value) : StateT S right Value :=
  fun before => F (work.run before)
private theorem front_hom {S : Type} : Cslib.IsMonadHom (StateT S left) (StateT S right) (frontMap (F := F)) := by
  apply Cslib.IsMonadHom.mk'
  · intro Value value
    funext before
    exact hom.map_pure _
  · intro Value Next work next
    funext before
    change F ((work >>= next).run before) = _
    rw [StateT.run_bind, hom.map_bind]
    rfl
omit [LawfulMonad left] [LawfulMonad right] in
private theorem front_lift {S Value : Type} (work : left Value) :
    frontMap (F := F) (StateT.lift work : StateT S left Value) = StateT.lift (F work) := by
  funext before
  change F ((StateT.lift work : StateT S left Value).run before) =
    (StateT.lift (F work) : StateT S right Value).run before
  simp only [StateT.run_lift, hom.map_bind, hom.map_pure]

private theorem finished_map
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service left Encoded)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    frontMap (F := F) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
        (fun control ref initial => F (service control ref initial)) control reference initial := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  rw [(front_hom hom).map_bind, front_lift hom]
  apply bind_congr
  intro reply
  funext before
  exact hom.map_pure _

/-- The common interpreter retains complete local frontend completion, including admission failures and the actual final control commit. -/
theorem complete_frontend_map
    (pin : session.ServerAuthenticationPin → left (RustM (core.option.Option session.ServerAuthenticationPin)))
    (present : U64 → left Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service left Encoded)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    F ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application).run front) =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        (fun request => F (hash request)) (fun current => F (pin current)) (F reserve)
        (fun key => F (present key)) (fun control ref initial => F (service control ref initial)) ready application).run front := by
  have mapped := stage_map (front_hom (S := RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) hom)
    (fun request => StateT.lift (hash request)) (StateT.lift reserve)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    (StateT.lift (pin front.pin)) (fun key => StateT.lift (present key)) front.control ready application
  simp only [front_lift hom, finished_map hom] at mapped
  exact congrArg (fun work => work.run front) mapped

end FrontendMap
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_frontend_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_frontend_map
