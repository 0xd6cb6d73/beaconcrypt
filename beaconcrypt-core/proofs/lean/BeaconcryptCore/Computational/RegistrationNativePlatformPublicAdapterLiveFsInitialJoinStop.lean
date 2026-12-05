-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinStopZero
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopSchedules
/-! The exact same-world stop law is averaged through the original production sample, preparation and physical startup. The original target-key probe, all event gates and both lineage thresholds remain unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}

/-- Averaging the same pointwise equality preserves the original full keyed probe and original sample. -/
theorem initial_sample_stop (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    (wire : RegistrationNativeWire.Wire)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (sample : ProbComp World) :
    Pr{let value ← game cfg.setup.source sample coins (targetProbe tposI (initialClient cfg rootIndex target bit previous ready adversary)) (fun _ => 0) (okTarget (okI cfg.setup.source wire budget target winning guess bit) candsI) (fun direction probed => spanI direction probed.1) (fun probed => candsI probed.1)}[value = true] =
    Pr{let value ← game cfg.setup.source sample coins (targetProbe tposI (initialClient cfg rootIndex target bit previous ready adversary)) (fun _ => 1) (okTarget (okI cfg.setup.source wire budget target winning guess bit) candsI) (fun direction probed => spanI direction probed.1) (fun probed => candsI probed.1)}[value = true] := by
  rw [targetProbe_game, targetProbe_game]
  simp only [map_bind, Functor.map_map]
  exact prEvent_bind_congr_of_support sample _ _ fun world _ =>
    initial_world_stop wire target winning guess bit world cfg rootIndex previous ready adversary
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
variable {Error : Type}
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterServerConstructorPrimitive.Standard]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The literal initial startup has exactly the same true mass at stop zero and the original initial stop schedule. -/
theorem initial_stop_step (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    Pr{let value ← initialHandleGame (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning (production setup.source) (fun _ => 0)}[value = true] =
    Pr{let value ← initialHandleGame (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning (production setup.source) (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopAt target index)}[value = true] := by
  unfold initialHandleGame initialHandleGameAt
  simp only [Bool.and_true, map_bind]
  apply prEvent_bind_congr_of_support _ _ _
  intro packet _
  cases found : packet.val.1.ready with
  | none => rfl
  | some ready =>
    simp only [map_bind]
    apply prEvent_bind_congr_of_support _ _ _
    intro prepared _
    exact initial_sample_stop
      (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
      index.val canonical target winning (guess ready.initial.public) bit previous ready adversary (production setup.source)

#guard_full_output_values initial_sample_stop includes [targetProbe_game, initial_world_stop, prEvent_bind_congr_of_support]
#guard_full_output_values initial_stop_step includes [initial_sample_stop, prEvent_bind_congr_of_support]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_sample_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_sample_stop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_stop_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_stop_step
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
