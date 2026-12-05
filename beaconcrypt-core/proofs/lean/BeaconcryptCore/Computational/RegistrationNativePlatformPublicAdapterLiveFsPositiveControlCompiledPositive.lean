-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalKeyedEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSampling
/-! The unchanged probed compiled experiment retains its original physical, Prepared and World samplers before the same complete keyed event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The original target probe maps the SAME complete actual client result, with physical failure, OWN Ready, ONE Prepared and the original stage-two sampler unchanged. -/
theorem compiled_keyed_run (direction : Direction) (winning : Bool) :
    compiled direction winning = (do
      let physical ← RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := 1) controlTag controlHmac
      match physical.val.1.ready with
      | none => pure false
      | some ready => do
          let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2
          let cfg := controlRuntime ready.initial prepared
          let world ← CellService.cells (fun other => if other = direction then 3 else 1)
          CellService.eventK cfg.setup.source world
            (fun point => okAt cfg.setup.source.crypto controlBudget (fun _ => true) (fun _ => false)
                controlTarget controlIndex winning point &&
              decide (tposAt cfg.setup.source.crypto controlBudget controlTarget controlIndex point = some (direction, 2)))
            (spanAt cfg.setup.source.crypto controlBudget controlTarget controlIndex)
            (candsAt controlBudget controlTarget controlIndex)
            (tposAt cfg.setup.source.crypto controlBudget controlTarget controlIndex) <$>
              simulateQ (CellService.impl cfg.setup.source world (stopFrom direction 2) + CellService.coins)
                (handleClient cfg 0 controlTarget ⟨0, 0⟩ () ready (controlAdversary direction))) := by
  unfold compiled RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth
    RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt
  apply bind_congr
  intro physical
  cases physical.val.1.ready with
  | none => rfl
  | some ready =>
    apply bind_congr
    intro prepared
    rw [CellService.targetProbe_game]
    rfl

/-- The SAME original physical/Prepared/client witness lies in the original compiled sampler with the complete keyed event true. -/
theorem compiled_true_supported (direction : Direction) (winning : Bool) :
    true ∈ support (compiled direction winning) := by
  let fixed := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    reply, client, after, member, nonnull, selected, single, fresh, candidates, keyed⟩ :=
      physical_prepared_keyed_event_supported (n := 1) fixed direction winning
  rw [compiled_keyed_run]
  refine (mem_support_bind_iff _ _ _).2 ⟨physical, sampled, ?_⟩
  rw [returned]
  refine (mem_support_bind_iff _ _ _).2 ⟨prepared, preparedSupport, ?_⟩
  rw [samePrepared]
  refine (mem_support_bind_iff _ _ _).2 ⟨controlWorld direction, controlWorld_supported direction, ?_⟩
  rw [support_map]
  exact ⟨(reply, (client, after)), member, keyed⟩

/-- The literal original probed depth-two experiment has positive true mass for either direction and both winning modes. -/
theorem compiled_positive (direction : Direction) (winning : Bool) :
    0 < 𝒟[compiled direction winning] {true} := by
  exact (OracleComp.mem_support_iff_evalDist_singleton_pos (compiled direction winning) true).mp
    (compiled_true_supported direction winning)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled_keyed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled_keyed_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled_true_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled_true_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled_positive
