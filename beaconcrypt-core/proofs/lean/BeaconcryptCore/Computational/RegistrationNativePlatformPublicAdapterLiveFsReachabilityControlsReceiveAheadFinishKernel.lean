-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftWorld
import BeaconcryptCore.Refinement.RatchetStructural
/-! Structural validity of the seed kernels the registration installs. Both role kernels of a seed (`PqxdhRecordLiftWorld.kernel`) are built by the extracted counter constructor `ConcreteRatchetKernel.from_counters`, so each one is structurally valid (`ValidRefined`) and its skipped-key cache is empty. This is a statement about the actual constructor for every seed and both roles; it adds no premise. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel

/-- Every kernel returned by the counter constructor is structurally valid with an empty skipped-key cache. -/
theorem from_counters_facts (send receive : Std.U64) (sendChain receiveChain : RatchetChain) (kernel : ConcreteRatchetKernel)
    (built : ConcreteRatchetKernel.from_counters send receive sendChain receiveChain = ok kernel) :
    refined.ValidRefined kernel.refined ∧ kernel.refined.control.receive_cache.len.val = 0 := by
  obtain ⟨state, run, valid, _, _, _, _⟩ :=
    refined.from_counters_valid (Material := RatchetMaterial) send receive sendChain receiveChain
  obtain ⟨control, controlRun, _, _, _, length⟩ := ratchet.control.from_counters_valid send receive
  simp only [ConcreteRatchetKernel.from_counters, run, bind_tc_ok, RustM.ok.injEq] at built
  subst built
  refine ⟨valid, ?_⟩
  let slots : Std.Array (core.option.Option (refined.CachedReceiveKey RatchetMaterial)) 50#usize :=
    ⟨List.replicate 50 core.option.Option.None, by simp⟩
  have unfolded : refined.RefinedRatchet.from_counters RatchetMaterial send receive sendChain receiveChain =
      ok { control := control, send_chain := sendChain, receive_chain := receiveChain, receive_slots := slots } := by
    simp only [refined.RefinedRatchet.from_counters, controlRun, bind_tc_ok, refined.empty_material_slots]
    rfl
  rw [run, RustM.ok.injEq] at unfolded
  rw [unfolded]
  change control.receive_cache.len.val = 0
  rw [length]
  rfl

/-- Both role kernels of every seed are structurally valid with an empty skipped-key cache. -/
theorem kernel_valid (role : PqxdhRecordLiftInterface.Role) (seed : PqxdhRecordLiftSeed.Seed) :
    refined.ValidRefined (PqxdhRecordLiftWorld.kernel role seed).refined ∧
      (PqxdhRecordLiftWorld.kernel role seed).refined.control.receive_cache.len.val = 0 := by
  have built := PqxdhRecordLiftWorld.kernel_exact role seed
  cases role
  · change PqxdhRecordLiftSeed.serverKernel seed = .ok _ at built
    exact from_counters_facts _ _ _ _ _ built
  · change PqxdhRecordLiftSeed.beaconKernel seed = .ok _ at built
    exact from_counters_facts _ _ _ _ _ built

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel.from_counters_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel.from_counters_facts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel.kernel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel.kernel_valid
