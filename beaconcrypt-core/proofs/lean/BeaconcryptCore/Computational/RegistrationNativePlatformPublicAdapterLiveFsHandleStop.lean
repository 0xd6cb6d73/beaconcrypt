-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessGames
/-! Raising an eligible stop leaves the exact keyed Handle game probability unchanged. The proof averages the actual per-world source result through the literal physical startup and Prepared sample. The production instance protects both initializer halves without another root draw or loss. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)


variable (target : Session budget) (index : Fin (budget.accept + budget.finish)) (winning : Bool)
variable (sample : ProbComp CellService.World) (lower upper : Direction → Nat)
variable (selector : HPoint n source P KemSK Value → Bool)

/-- Every supplied world sampler preserves the exact keyed game under pointwise ordered, publicly eligible stops. -/
theorem stop_raise (ordered : ∀ direction, lower direction ≤ upper direction)
    (hspan : ∀ point, (okAt setup.source.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt setup.source.crypto budget target index direction point) :
    Pr{let result ← (handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample lower selector)}[result = true] =
    Pr{let result ← (handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample upper selector)}[result = true] := by
  unfold handleGameAt
  apply prEvent_bind_congr
  intro packet
  cases packet.val.1.ready with
  | none => rfl
  | some ready =>
    apply prEvent_bind_congr
    intro prepared
    exact client_game_raise
      (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
        configuration ready.initial.created ready.initial.credential target prepared)
      index.val target bounds previous ready adversary lower upper filter guess index winning selector sample ordered hspan

/-- The generic stop-raising interface in each arbitrary fixed service world. -/
theorem stop_raise_world (world : CellService.World) (ordered : ∀ direction, lower direction ≤ upper direction)
    (hspan : ∀ point, (okAt setup.source.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt setup.source.crypto budget target index direction point) :
    Pr{let result ← (handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning (pure world) lower selector)}[result = true] =
    Pr{let result ← (handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning (pure world) upper selector)}[result = true] :=
  stop_raise configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
    (pure world) lower upper selector ordered hspan

/-- The original production Handle game is unchanged when both initializer halves and the root become protected. -/
theorem stop_step :
    Pr{let result ← (handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning (CellService.production setup.source) (fun _ => 0))}[result = true] =
    Pr{let result ← (handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning (CellService.production setup.source) (stopAt target index))}[result = true] := by
  exact stop_raise configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
    (CellService.production setup.source) (fun _ => 0) (stopAt target index) (fun _ => true)
    (fun _ => Nat.zero_le _) (fun point _eligible direction => stopAt_span setup.source.crypto budget target index point direction)
#guard_full_output_values stop_raise includes [client_game_raise, prEvent_bind_congr]
#guard_full_output_values stop_raise_world includes [stop_raise]
#guard_full_output_values stop_step includes [stop_raise, stopAt, stopAt_span,
  CellService.production]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_raise

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_raise_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_raise_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_step
