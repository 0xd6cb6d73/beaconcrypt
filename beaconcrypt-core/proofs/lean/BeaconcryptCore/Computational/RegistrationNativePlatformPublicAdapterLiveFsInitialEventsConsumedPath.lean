-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedRegistration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedQuietStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
/-! The same adaptive current source run carries every actual registration-root receipt and complete source material positions through all command classes and literal current-field reads. Read-dependent continuations retain their actual callback choices and complete chronological tape. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

/-- Every actual original callback preserves consumed first receive positions in established Beacon slots. -/
theorem logged_query_zero (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : LoggedConsumed configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before)) :
    LoggedConsumed configuration created credential after := by
  classical
  by_cases quiet : LowQuiet selected
  · exact logged_quiet_zero configuration created credential selected quiet before after reply prior supported
  · cases selected with
    | inr refused => exact (quiet trivial).elim
    | inl selected => cases selected with
      | inl coin => exact (quiet trivial).elim
      | inr command => cases command with
        | build handle payload =>
          exact logged_build_zero configuration created credential before after handle payload reply supported prior
        | finish index input =>
          exact logged_finish_zero configuration created credential before after index input reply supported prior
        | _ => exact (quiet trivial).elim

/-- The same complete chronological source callback path preserves consumed index zero. -/
theorem logged_path_zero (before after : Base)
    (calls : List (RegistrationNativeStageTrace.Call RegistrationNativePlatformPublicAdapterLowSpec.Spec Base))
    (actual : RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) before calls after)
    (prior : LoggedConsumed configuration created credential before) :
    LoggedConsumed configuration created credential after := by
  revert prior
  induction actual with
  | nil => exact fun prior => prior
  | cons call called _rest _last _following ih =>
    intro prior
    exact ih (logged_query_zero configuration created credential call.query call.before call.after call.reply prior called)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_query_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_query_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_path_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_path_zero
