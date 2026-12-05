-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSource
/-! Both complete original marginals and initialized constructor provenance come from one deterministic source run. The actual Configuration, supported constructor packet and same KEM Prepared value are retained. Every reached current root and ordered snapshot is classified by its stable source ordinal, with the original owner kind; no byte comparison, caller execution law, initial emptiness or log cap is assumed. -/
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

theorem source_provenance {Value : Type} (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (index : Fin (budget.accept + budget.finish))
    (root : PqxdhSecretInputKdf.RootOutput)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
    let work := initializedObserver cfg index.val target bounds previous ready adversary
    (Prod.map id eraseClientO <$> work = handleClient cfg index.val target bounds previous ready adversary) ∧
    (Prod.map id (projectClientO cfg root) <$> simulateQ (cells cfg root) work =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        budget.create target.2 target.1.val ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
        setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val) prepared index.val root)
        (adversary ready.initial.public)).run
          (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged
            (RegistrationNativeKemServerState.project ready.initial.state, previous))) ∧
    (∀ result ∈ support work, JointInvO setup.hmac index.val result.2 ∧
      (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf (budget.accept + budget.finish)
        (result.1, projectClientO cfg root result.2) = some index ↔ HeadRootH (eraseClientO result.2).1)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  refine ⟨initializedObserver_handle cfg index.val target bounds previous ready adversary,
    initializedObserver_source configuration target prepared objects ensureInit serverEd bounds previous identityIndex identifier rng
      packet ready returned index.val root adversary, ?_⟩
  intro result supported
  exact ⟨initializedObserver_inv cfg index.val target bounds previous ready adversary result supported,
    initialized_head_index cfg index target bounds previous ready adversary result supported root⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_provenance
