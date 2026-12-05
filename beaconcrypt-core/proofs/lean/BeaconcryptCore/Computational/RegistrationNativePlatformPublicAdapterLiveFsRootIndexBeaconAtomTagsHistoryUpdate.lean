-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHistoryBase
/-! The generic root-table update retains historical Beacon receipts. A new successful Finish uses only the receipt of that actual callback; Build installs a Server root. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (updateG finishG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots build)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
variable {source : RegistrationNativeMldsa.Source}
local notation "Owners" => RegistrationNativeBeaconFrontend.State source
local notation "Receipt" => Nat → Nat → Slice U8 → Option PqxdhCorrelatedExtractFamily.Message → Prop
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec

def FinishMakes (receipt : Receipt) (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry) :
    (query : (Low).Domain) → (Low).Range query → Option RootT → Prop
  | .inl (.inr (.finish index _)), reply, last =>
      ∀ application, reply = some application → ∀ root, last = some root → StoredBirth receipt owners transcript index root.2
  | _, _, _ => True

theorem update_root_births (receipt : Receipt) (owners : Owners) (transcript : List PqxdhDeploymentInterface.Entry)
    (roots : Roots RootT) (query : (Low).Domain) (reply : (Low).Range query) (last : Option RootT) (tokens : Nat → Option RootT)
    (prior : RootBirths receipt owners transcript roots) (born : FinishMakes receipt owners transcript query reply last) :
    RootBirths receipt owners transcript (updateG query reply last tokens roots) := by
  classical
  rcases query with (coin | command) | refused
  · exact prior
  · cases command with
    | build handle payload =>
      cases reply with
      | none => exact prior
      | some response =>
        intro owner info found
        by_cases same : owner = .serverPeer response.keyId
        · subst owner
          simp only [updateG, build, Function.update_self, Option.map_eq_some_iff] at found
          obtain ⟨root, _, rfl⟩ := found
          exact ⟨rfl, fun index impossible => by cases impossible⟩
        · exact prior owner info (by simpa only [updateG, build, Function.update_of_ne same] using found)
    | finish index raw =>
      cases reply with
      | none => exact prior
      | some application =>
        intro owner info found
        by_cases same : owner = .beacon index
        · subst owner
          simp only [updateG, finishG, Function.update_self, Option.map_eq_some_iff] at found
          obtain ⟨root, selected, rfl⟩ := found
          refine ⟨rfl, ?_⟩
          intro target identified
          cases identified
          exact born application rfl root selected
        · exact prior owner info (by simpa only [updateG, finishG, Function.update_of_ne same] using found)
    | _ => exact prior
  · exact prior

theorem history_done_frame (before after : Owners) (transcript later : List PqxdhDeploymentInterface.Entry)
    (done : ∀ index, NativeDone index before → NativeDone index after)
    (same : ∀ index, PqxdhDeploymentTranscript.finishOf later index = PqxdhDeploymentTranscript.finishOf transcript index)
    (prior : HistoryDone before transcript) : HistoryDone after later := by
  intro index raw found
  exact done index (prior index raw (by rw [← same index]; exact found))
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.FinishMakes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.FinishMakes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.update_root_births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.update_root_births

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.history_done_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.history_done_frame
