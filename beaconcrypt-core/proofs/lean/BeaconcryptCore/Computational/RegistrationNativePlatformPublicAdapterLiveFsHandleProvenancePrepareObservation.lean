-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceObservationLemmas
/-! Actual Finish preparation preserves root observations through missing owners, all phases, response authentication, aborts, failures and divergence. Each observation fact follows from the original source frontend. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem beacon_rejected_stable {Value : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value) :
    ObsStable (beaconRejectedH (n := n) (P := P) (KemSK := KemSK) owner reply) :=
  frontend_observed_stable _ _

theorem prepare_choice_stable (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    ObsStable (prepareChoiceH (n := n) (P := P) (KemSK := KemSK) index owner oneTime reply) := by
  cases reply with
  | fail failure | div => exact obs_map _ _ (beacon_rejected_stable owner _)
  | ok answer =>
      cases answer with
      | Err failed => cases failed with
        | Rejected _ => exact obs_map _ _ (frontend_observed_stable _ _)
        | Aborted _ => exact obs_map _ _ (beacon_rejected_stable owner _)
      | Ok authenticated => exact obs_pure _

theorem prepare_active_stable {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    ObsStable (prepareActiveH (n := n) (P := P) setup index owner oneTime pending aborted packet) := by
  unfold prepareActiveH
  exact obs_bind _ _ (frontend_observed_stable _ _) (prepare_choice_stable index owner oneTime)

/-- Every actual owner/phase/authentication branch preserves the private root observations. -/
theorem prepare_finish_stable {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket) :
    ObsStable (prepareFinishH (n := n) (source := source) (P := P) setup index packet) := by
  intro owners environment before result supported
  simp only [prepareFinishH, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
      simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ rfl
  | some saved =>
      simp only [found] at supported
      cases phase : saved.phase with
      | fresh | freshWithCoins scalar | established completed | aborted control =>
          simp only [phase, StateT.run_pure, mem_support_pure_iff] at supported
          exact supported.symm ▸ rfl
      | initSent pending scalar =>
          simp only [phase] at supported
          cases terminal : pending.aborted_state with
          | fail failure | div =>
              simp only [terminal, StateT.run_pure, mem_support_pure_iff] at supported
              exact supported.symm ▸ rfl
          | ok aborted =>
              simp only [terminal] at supported
              exact prepare_active_stable setup index saved scalar pending aborted packet owners environment before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_rejected_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_rejected_stable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.prepare_choice_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.prepare_choice_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.prepare_active_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.prepare_active_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.prepare_finish_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.prepare_finish_stable
