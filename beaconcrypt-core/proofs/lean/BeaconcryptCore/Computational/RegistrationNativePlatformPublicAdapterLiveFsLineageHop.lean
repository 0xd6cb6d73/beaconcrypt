-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopResources
/-! The actual above-depth games differ by the prescribed single selected-lineage cell hop. Exact distribution transports retain the original keyed event, startup and stops; the bound is the same six-term loss averaged once on their shared draws. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

open RegistrationNativePlatformPublicAdapterLiveFsStartHop (meanLoss)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects depthBound)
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



attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient

/-- The original keyed above-depth hop has exactly the prescribed once-averaged six-term lineage loss. -/
theorem line_hop (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (j : Nat) (winning : Bool) (qRead : Nat)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (_within : j + 1 < depthBound budget) :
    ENNReal.ofReal
      ((RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above (n := n) configuration identityIndex identifier rng
        bounds adversary budget filter guess previous target index direction j (j + 1) winning).boolDistance
       (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above (n := n) configuration identityIndex identifier rng
        bounds adversary budget filter guess previous target index direction (j + 1) (j + 1) winning)) ≤
    lineLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index direction j winning qRead := by
  have left := (above_lineage (n := n) configuration identityIndex identifier rng bounds adversary budget
    filter guess previous target index direction j j winning).evalDist_eq
  have right := (above_lineage (n := n) configuration identityIndex identifier rng bounds adversary budget
    filter guess previous target index direction (j + 1) j winning).evalDist_eq
  simpa only [ProbComp.boolDistance, left, right] using
    (source_hop (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index direction j winning qRead correct respects)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.line_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.line_hop
