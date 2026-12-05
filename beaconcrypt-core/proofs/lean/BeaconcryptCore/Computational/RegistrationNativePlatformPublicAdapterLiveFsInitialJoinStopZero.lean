-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinStopWord
/-! A marked protected read contradicts the same full keyed initial event. Actual cold startup supplies the entering invariant, so both stop-world zero hypotheses are derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (track)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime StateH initializedRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RawCtxFreshChainCut (concreteChain)
open RawCtxSelectedQueryTrace (rootVector rootVector_concrete)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}
variable (crypto : FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (winning : Bool) (guess : Value → Bool) (bit : Bool)
variable (world : World)
local notation "Point" => IPoint n source P KemSK Value

/-- A marked lower read either raises the client flag or discloses an excluded root/lineage value. -/
theorem initial_lower_event_false (point : Point)
    (prior : ClientInv (ProtectedValue crypto world (fun _ => 1)) point.2.1.core true) :
    eventK crypto world (okI crypto wire budget target winning guess bit) spanI candsI tposI point = false := by
  apply Bool.eq_false_iff.mpr
  intro success
  rcases prior rfl with raised | ⟨value, protectedValue, known⟩
  · simp [eventK, event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, okI, raised] at success
  · rcases protectedValue with ⟨_, rfl⟩ | ⟨direction, depth, earlier, rfl⟩
    · have found : world.root ∈ candsI point := by
        exact List.mem_map.mpr ⟨_, known, rootVector_concrete _⟩
      simp [eventK, event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, found] at success
    · have found : ∃ direction, ∃ depth < spanI direction point,
          RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt crypto
            (world.start direction) (world.cells direction) depth ∈ candsI point := by
        exact ⟨direction, depth, earlier, List.mem_map.mpr ⟨_, known, rootVector_concrete _⟩⟩
      simp [eventK, event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, found] at success
/-- Under the stopped interpreter a marked read forces the original rejecting flag. -/
theorem initial_upper_event_false (point : Point)
    (prior : ClientInv (fun _ => False) point.2.1.core true) :
    eventK crypto world (okI crypto wire budget target winning guess bit) spanI candsI tposI point = false := by
  rcases prior rfl with raised | ⟨_, impossible, _⟩
  · simp [eventK, event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, okI, raised]
  · exact False.elim impossible

variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)

/-- The actual cold initial client supplies the lower zero hypothesis internally. -/
theorem initial_zero_lower (lower : Direction → Nat) :
    Pr{let result ← (simulateQ (track (prot (fun _ => 1))
      (impl cfg.setup.source world lower + coins))
      (initialClient cfg rootIndex target bit previous ready adversary)).run false}[
      eventK cfg.setup.source world (okI cfg.setup.source wire budget target winning guess bit)
        spanI candsI tposI result.1 = true ∧ result.2 = true] = 0 := by
  rw [prEvent_eq_zero_iff]
  intro result supported success
  have valid := initial_tracked_program_lower (initializedRuntime cfg ready.initial) rootIndex target world
    lower (fun _ => 1) RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
    (some target.2.val) bit (adversary ready.initial.public) initialClientGI
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
      (RegistrationNativeKemServerState.project ready.initial.state, previous), false)
    (by intro impossible; cases impossible) result supported
  rw [success.2] at valid
  have failed := initial_lower_event_false cfg.setup.source wire target winning guess bit world result.1 valid
  simp [failed] at success
/-- The actual cold initial client also supplies the stopped zero hypothesis internally. -/
theorem initial_zero_upper :
    Pr{let result ← (simulateQ (track (prot (fun _ => 1))
      (impl cfg.setup.source world (fun _ => 1) + coins))
      (initialClient cfg rootIndex target bit previous ready adversary)).run false}[
      eventK cfg.setup.source world (okI cfg.setup.source wire budget target winning guess bit)
        spanI candsI tposI result.1 = true ∧ result.2 = true] = 0 := by
  rw [prEvent_eq_zero_iff]
  intro result supported success
  have valid := initial_tracked_program_upper (initializedRuntime cfg ready.initial) rootIndex target world
    (fun _ => 1) RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
    (some target.2.val) bit (adversary ready.initial.public) initialClientGI
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
      (RegistrationNativeKemServerState.project ready.initial.state, previous), false)
    (by intro impossible; cases impossible) result supported
  rw [success.2] at valid
  have failed := initial_upper_event_false cfg.setup.source wire target winning guess bit world result.1 valid
  simp [failed] at success

/-- The original same-world keyed initial event has exactly the same mass before and after stop one. -/
theorem initial_world_stop :
    Pr{let result ← simulateQ (impl cfg.setup.source world (fun _ => 0) + coins) (initialClient cfg rootIndex target bit previous ready adversary)}[
      eventK cfg.setup.source world (okI cfg.setup.source wire budget target winning guess bit)
        spanI candsI tposI result = true] =
    Pr{let result ← simulateQ (impl cfg.setup.source world (fun _ => 1) + coins) (initialClient cfg rootIndex target bit previous ready adversary)}[
      eventK cfg.setup.source world (okI cfg.setup.source wire budget target winning guess bit)
        spanI candsI tposI result = true] := by
  exact stop_world cfg.setup.source world (fun _ => 1)
    (initialClient cfg rootIndex target bit previous ready adversary)
    (eventK cfg.setup.source world (okI cfg.setup.source wire budget target winning guess bit) spanI candsI tposI)
    (initial_zero_lower wire target winning guess bit world cfg rootIndex previous ready adversary (fun _ => 0))
    (initial_zero_upper wire target winning guess bit world cfg rootIndex previous ready adversary)
#guard_full_output_values initial_lower_event_false includes [rootVector_concrete]
#guard_full_output_values initial_upper_event_false includes [False.elim]
#guard_full_output_values initial_zero_lower includes [initial_tracked_program_lower, initial_lower_event_false, prEvent_eq_zero_iff]
#guard_full_output_values initial_zero_upper includes [initial_tracked_program_upper, initial_upper_event_false, prEvent_eq_zero_iff]
#guard_full_output_values initial_world_stop includes [stop_world, initial_zero_lower, initial_zero_upper]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_lower_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_lower_event_false
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_upper_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_upper_event_false
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_zero_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_zero_lower
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_zero_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_zero_upper
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_world_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_world_stop
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
