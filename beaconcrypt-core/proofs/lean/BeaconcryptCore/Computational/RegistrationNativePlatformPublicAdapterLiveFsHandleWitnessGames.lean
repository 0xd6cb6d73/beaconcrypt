-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSourceRuntime
/-! Hybrid games retain the literal physical startup and every failed startup outcome. A successful Ready samples the same KEM Prepared once, then runs the actual Handle client in the supplied cell world with the accepted final material probe. The sampler owns its root draw and stop remains an explicit argument. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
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

/-- Literal startup, the same successful source Ready and Prepared, and the keyed probed frozen cell game. -/
noncomputable def handleGameAt (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp CellService.World) (stop : Direction → Nat)
    (selector : HPoint n source P KemSK Value → Bool) : ProbComp Bool := do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure false
  | some ready => do
    let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
    let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared
    CellService.game setup.source sample CellService.coins
      (CellService.targetProbe (tposAt setup.source.crypto budget target index)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient cfg index.val target
          bounds previous ready adversary)) stop
      (CellService.okTarget
        (fun point => okAt setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun direction probed => spanAt setup.source.crypto budget target index direction probed.1)
      (fun probed => candsAt budget target index probed.1)

/-- The unrestricted hybrid game uses the same literal startup and probe with a true public selector. -/
noncomputable def handleGame (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp CellService.World) (stop : Direction → Nat) : ProbComp Bool :=
  handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning sample stop (fun _ => true)

#guard_full_output_values handleGameAt includes [RegistrationNativePlatformPublicAdapterInitializationPhysical.sample,
  RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare,
  RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient,
  CellService.game, CellService.targetProbe, CellService.okTarget]
#guard_full_output_values handleGame includes [handleGameAt]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGame
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
