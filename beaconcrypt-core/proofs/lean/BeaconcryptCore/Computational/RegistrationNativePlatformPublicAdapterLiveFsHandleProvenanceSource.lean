-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSourceInit
/-! The same world-free initialized observer has the complete original tagged source marginal. The literal Configuration ambient, actual Ready constructor state, same Prepared and pin cache are fixed by internal normalization, with no caller execution, field equality or initial-empty premise. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {E I R Error : Type} {base : OracleSpec I}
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
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
include objects serverEd

theorem initializedObserver_source {Value : Type} (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    Prod.map id (projectClientO (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared) root) <$>
      simulateQ (cells (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared) root)
        (initializedObserver (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
          index target bounds previous ready adversary) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        budget.create target.2 target.1.val ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
        setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val) prepared index root)
        (adversary ready.initial.public)).run
          (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged
            (RegistrationNativeKemServerState.project ready.initial.state, previous)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  let native := (RegistrationNativeKemServerState.project ready.initial.state, previous)
  have initialized : initializedRuntime cfg ready.initial = cfg :=
    sourceRuntime_initialized configuration ready.initial.created ready.initial.credential target prepared ready.initial
  have initial := source_initial_project configuration target prepared objects ensureInit serverEd
    previous identityIndex identifier rng packet ready returned root
  have handler := sourceRuntime_tagged (n := n) configuration ready.initial.created ready.initial.credential target prepared index root
    ready.initial.public.serverKeyId bounds (some target.2.val)
  calc
    _ = Prod.map id (projectClientO cfg root) <$> simulateQ (cells cfg root)
        ((simulateQ (clientO cfg index target cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val))
          (adversary ready.initial.public)).run (coldClientO native)) := by
      rw [initializedObserver, initialized]
    _ = (simulateQ (taggedClientB cfg index target ready.initial.public.serverKeyId bounds (some target.2.val) root)
        (adversary ready.initial.public)).run (projectClientO cfg root (coldClientO native)) :=
      (provenanceLayer cfg index target ready.initial.public.serverKeyId bounds (some target.2.val)).run root
        (adversary ready.initial.public) (coldClientO native) (coldClientO_inv cfg.setup.hmac index native)
    _ = _ := by rw [handler, initial]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver_source
