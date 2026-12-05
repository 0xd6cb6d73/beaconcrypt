-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWorldStorage
/-! Beacon legacy installation preserves the actual initSent and unused-slot checks, lazy resolution, shell, raw counters and complete reached World. Refusals perform no hidden sampling. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat}

private theorem resolve_owners (role : Role) (ref : KernelRef n) (before : WorldH n)
    (result : KernelH × WorldH n)
    (supported : result ∈ support ((resolveH role ref).run before)) :
    result.2.owners = before.owners := by
  cases ref with
  | known current =>
      simp only [resolveH, StateT.run_pure, mem_support_pure_iff] at supported
      subst supported
      rfl
  | hidden slot =>
      simp only [resolveH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨drawn, sampled, rfl⟩ := supported
      simp only [sampledH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at sampled
      obtain ⟨counts, _counted, rfl⟩ := sampled
      rfl

theorem beacon_install_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (owner : Nat) (shell : BeaconShell) (ref : KernelRef n) (before : WorldH n) :
    Prod.map id (nativeWorld crypto root) <$>
      simulateQ (CellService.worldZero crypto root) ((installBeaconRefH owner shell ref).run before) =
      (PqxdhRecordLiftWorld.installBeacon owner shell ref).run (nativeWorld crypto root before) := by
  by_cases admitted : PqxdhRecordLiftWorld.BeaconReady (nativeWorld crypto root before) owner ∧
      PqxdhRecordLiftWorld.Unused (nativeWorld crypto root before) .beacon ref
  · have allowed : (beaconReadyH before owner && unusedH before .beacon ref) = true := by
      simpa only [ready_source crypto root before owner, unused_source crypto root before .beacon ref, Bool.and_eq_true, decide_eq_true_eq] using admitted
    simp only [installBeaconRefH, PqxdhRecordLiftWorld.installBeacon, StateT.run,
      ite_eq_left allowed, ite_eq_left admitted, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
    have resolved := resolve_source crypto root .beacon ref before
    dsimp only [StateT.run] at resolved
    conv_rhs => erw [← resolved]
    rw [bind_map_left]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro result supported
    have unchanged := resolve_owners .beacon ref before result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (CellService.worldZero crypto root) _ supported)
    have marked : (markUsedH result.2 .beacon ref).owners = before.owners := by
      have kept : (markUsedH result.2 .beacon ref).owners = result.2.owners := by cases ref <;> rfl
      exact kept.trans unchanged
    change pure (true, nativeWorld crypto root
        { markUsedH result.2 .beacon ref with owners :=
          (markUsedH result.2 .beacon ref).owners.set owner (.established shell result.1) }) =
      pure (true, { PqxdhRecordLiftWorld.markUsed (nativeWorld crypto root result.2) .beacon ref with
        owners := (nativeWorld crypto root before).owners.set owner
          (.established shell (renderKernel crypto root result.1)) })
    rw [← mark_source crypto root result.2 .beacon ref]
    simp only [nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
      List.map_set, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase, marked]
  · have denied : ¬ ((beaconReadyH before owner && unusedH before .beacon ref) = true) := by
      simpa only [ready_source crypto root before owner, unused_source crypto root before .beacon ref, Bool.and_eq_true, decide_eq_true_eq] using admitted
    simp only [installBeaconRefH, PqxdhRecordLiftWorld.installBeacon, StateT.run,
      ite_eq_right denied, ite_eq_right admitted, simulateQ_pure, map_pure]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_install_source
