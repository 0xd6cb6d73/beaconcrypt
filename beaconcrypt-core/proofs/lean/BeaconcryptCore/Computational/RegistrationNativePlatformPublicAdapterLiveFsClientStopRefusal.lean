-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule
/-! Refusing the selected reveal does not alter any read allowed by the original stopped policy, using the actual source roster alignment. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (answer revealKem)
open RegistrationNativePlatformPublicAdapterLiveFsKemInterface (kemLive)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source} {budget : PqxdhDeploymentInterface.Budget}

/-- On actual aligned rosters, every unfiltered answer is unchanged by refusing the selected private KEM handle. -/
theorem answer_unrefused
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (native : RegistrationNativeExperiment.State n KemSK source)
    (aligned : RegistrationNativeKemRosterAlignment.Holds native)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (quiet : clientStop created credential target transcript (RegistrationNativeKemServerState.project native) request = false) :
    answer (KemSK := KemSK) created credential (some target.2.val) request (RegistrationNativeKemServerState.project native) =
      answer created credential none request (RegistrationNativeKemServerState.project native) := by
  cases request
  all_goals try rfl
  case beacon index field =>
    cases field
    all_goals try rfl
    case kem =>
      cases found : native.beacons[index]? with
      | none =>
        simp [answer, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
          RegistrationNativeKemServerState.ofNative, found]
      | some owner =>
        cases live : kemLive owner with
        | false =>
          simp [answer, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
            RegistrationNativeKemServerState.ofNative, found, live]
        | true =>
          have excluded : owner.kemHandle ≠ target.2.val := by
            rw [aligned.2 index owner found]
            intro same
            subst index
            simp [clientStop, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
              RegistrationNativeKemServerState.ofNative, found, live] at quiet
          simp [answer, RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
            RegistrationNativeKemServerState.ofNative, found, live, revealKem, Ne.symm excluded]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.answer_unrefused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStop.answer_unrefused
