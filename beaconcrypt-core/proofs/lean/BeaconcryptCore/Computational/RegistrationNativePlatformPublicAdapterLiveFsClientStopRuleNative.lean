-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule
/-! Native availability and roster alignment justify the executable stop policy. The native KEM read uses the owner's actual private pool row, including all phase and absent-owner branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
open RegistrationNativePlatformPublicAdapterLiveFsKemInterface (kemLive)
open RegistrationNativePlatformPublicAdapterLiveFsStopRule (stopRequest roster)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source} {budget : Budget}

/-- The exact stopped KEM address and actual availability equal the masked-client stop test. -/
theorem beacon_trigger (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (σ : Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (native : RegistrationNativeExperiment.State n KemSK source)
    (aligned : RegistrationNativeKemRosterAlignment.Holds native) (index : Nat) :
    (stopRequest σ transcript (roster native) (.beacon index .kem) &&
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.beacon index .kem) native).isSome) =
    (decide (index = σ.2.val) && (native.beacons[index]?).any kemLive) := by
  cases found : native.beacons[index]? with
  | none =>
    simp [stopRequest, roster, List.getElem?_map, found]
  | some owner =>
    have available := beacon_available created credential native aligned index owner found
    simp [stopRequest, roster, List.getElem?_map, found, aligned.2 index owner found, available]


/-- The private client policy equals the actual native stop predicate at every request on maintained aligned states. -/
theorem native_trigger (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (σ : Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (native : RegistrationNativeExperiment.State n KemSK source)
    (aligned : RegistrationNativeKemRosterAlignment.Holds native) (request : Request) :
    (stopRequest σ transcript (roster native) request &&
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native).isSome) =
    clientStop created credential σ transcript (RegistrationNativeKemServerState.project native) request := by
  cases request
  all_goals try rfl
  case tokenRoot session =>
    simp [clientStop, stopRequest, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.toNative]
    rfl
  case tokenInput session =>
    simp [clientStop, stopRequest, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.toNative]
    rfl
  case beacon index field =>
    cases field
    case kem =>
      simpa only [clientStop, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
        RegistrationNativeKemServerState.ofNative] using beacon_trigger created credential σ transcript native aligned index
    all_goals rfl


#guard_full_output_values clientStop includes [
  RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession,
  RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive,
  RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read]
#guard_full_output_values clientStop excludes [
  RegistrationNativePlatformPublicAdapterLiveFsStopHandler.triggered,
  RegistrationNativePlatformPublicAdapterLiveFsStopRule.stopRequest,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected]
#guard_full_output_values beacon_trigger includes [beacon_available]
#guard_full_output_values native_trigger includes [beacon_trigger]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.beacon_trigger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.beacon_trigger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.native_trigger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.native_trigger
