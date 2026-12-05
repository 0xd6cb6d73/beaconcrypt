-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewSession
/-! The complete actual callback table combines source-derived Server opening-token updates with privately observed Beacon Finish updates. Every other source callback preserves birth metadata. The same source occurrence supplies the tested Server session; no root bytes select historical metadata. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView
section Pure
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots finishUpdate)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)

/-- Compute only the actual Build or Finish metadata update from the callback reply and opening client. -/
noncomputable def clientUpdate : (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) →
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query → Obs →
    RegistrationNativeKemServerState.State n mlSource → ClientRoots → ClientRoots
  | .inl (.inr (.build handle _)), reply, _, opening, roots => buildUpdate handle reply opening roots
  | .inl (.inr (.finish index _)), reply, obs, _, roots => finishUpdate index reply obs roots
  | _, _, _, _, roots => roots

private theorem clientUpdate_quiet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : Obs)
    (opening : RegistrationNativeKemServerState.State n mlSource)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet query) :
    clientUpdate query reply obs opening = id := by
  rcases query with ((coin | command) | refused)
  all_goals try rfl
  cases command
  all_goals simp_all only [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet]
  all_goals funext roots
  all_goals rfl
end Pure

open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame (rootsOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

/-- Every supported original callback has exactly its executable client metadata update, including all failed and quiet paths. -/
theorem roots_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Joint) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    rootsOf configuration created credential after =
      clientUpdate query reply (newObs before.2.2 after.2.2) (opening configuration created credential before)
        (rootsOf configuration created credential before) := by
  classical
  by_cases quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet query
  · rw [clientUpdate_quiet query reply _ _ quiet]
    exact RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.quiet_step
      configuration created credential correct query quiet before after reply supported
  · rcases query with ((coin | command) | refused)
    all_goals try exact False.elim (quiet (by trivial))
    cases command
    all_goals try exact False.elim (quiet (by trivial))
    case build handle payload =>
      exact build_step configuration created credential correct before after handle payload reply supported
    case finish index input =>
      exact RegistrationNativePlatformPublicAdapterLiveFsBeaconView.finish_step
        configuration created credential correct before after index input reply supported

#guard_full_output_values roots_step includes [build_step,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconView.finish_step,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.quiet_step]
#guard_full_output_values clientUpdate includes [buildUpdate,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate]
#guard_full_output_values clientUpdate excludes [
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.roots,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf,
  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.roots_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.roots_step
