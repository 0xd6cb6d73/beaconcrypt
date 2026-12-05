-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenanceCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSourceInit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagPin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClient
/-! The same initialized Ready, explicit previous state and public adversary determine both full observer and original initial client. Exact marginals retain actual captured metadata and all Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime StateH CellSpec cells wordH)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack Layer)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (cold)

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (initializedRuntime)
variable {E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
section Initialized
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)

/-- The actual initialized Ready supplies the SAME public adversary input and literal native cold state. -/
noncomputable def initializedInitialObserver (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value) :
    OracleComp CellSpec (Value × ClientStateOI n source P KemSK) :=
  (simulateQ (initialObserver (initializedRuntime cfg ready.initial) rootIndex target bit)
    (adversary ready.initial.public)).run
      (coldInitialO (RegistrationNativeKemServerState.project ready.initial.state, previous))

/-- Literal initialized startup internally supplies the invariant on this SAME full supported result. -/
theorem initializedInitialObserver_inv (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (result : Value × ClientStateOI n source P KemSK)
    (supported : result ∈ support (initializedInitialObserver cfg rootIndex target bit previous ready adversary)) :
    InitialInvOI cfg.setup.hmac rootIndex result.2 :=
  initial_program_inv (initializedRuntime cfg ready.initial) rootIndex target bit
    (adversary ready.initial.public) _ (coldInitialO_inv cfg.setup.hmac rootIndex _) result supported

/-- Erasure retains the complete F42c initial client at the SAME Ready, previous state and public input. -/
theorem initial_erase_client (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value) :
    Prod.map id eraseInitialO <$> initializedInitialObserver cfg rootIndex target bit previous ready adversary =
      initialClient cfg rootIndex target bit previous ready adversary :=
  initialObserver_erase (initializedRuntime cfg ready.initial) rootIndex target bit
    (adversary ready.initial.public)
    (coldInitialO (RegistrationNativeKemServerState.project ready.initial.state, previous))

end Initialized

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {Error : Type}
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

/-- The source runtime is exactly the original F42d initial tagged stack with the SAME Prepared/root cache. -/
theorem initial_source_stack (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (rootIndex : Nat) (bit : Bool) (root : RootOutput) :
    initialTaggedClientB (sourceRuntime (n := n) configuration created credential target prepared) rootIndex target bit root =
      RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedStack setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
        target.2.val target.1.val created credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
        (some target.2.val) bit prepared rootIndex root := by
  simp only [initialTaggedClientB, taggedWordB, sourceRuntime_ambient]
  rfl

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
include objects serverEd

/-- The SAME physical packet and returned Ready initialize every initial byte coordinate exactly. -/
theorem initial_source_project (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (root : RootOutput) :
    projectInitialO (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared) root
      (coldInitialO (RegistrationNativeKemServerState.project ready.initial.state, previous)) =
      (initialClientGI, (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged
        (RegistrationNativeKemServerState.project ready.initial.state, previous)).2) := by
  have same := source_initial_project configuration target prepared objects ensureInit serverEd
    previous identityIndex identifier rng packet ready returned root
  have word := congrArg Prod.snd same
  apply Prod.ext
  · rfl
  · exact word

/-- The complete byte marginal is the original F42d tagged run at this SAME packet/Ready/Prepared/root. -/
theorem initial_source_provenance (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (rootIndex : Nat) (root : RootOutput) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value) :
    Prod.map id (projectInitialO (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared) root) <$>
      simulateQ (cells (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared) root)
        (initializedInitialObserver (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
          rootIndex target bit previous ready adversary) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedStack setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n)
          configuration ready.initial.created ready.initial.credential)
        target.2.val target.1.val ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
        (some target.2.val) bit prepared rootIndex root) (adversary ready.initial.public)).run
          (initialClientGI, (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged
            (RegistrationNativeKemServerState.project ready.initial.state, previous)).2) := by
  unfold initializedInitialObserver
  rw [sourceRuntime_initialized]
  rw [initial_cold_byte]
  rw [initial_source_project configuration target prepared objects ensureInit serverEd
    previous identityIndex identifier rng packet ready returned root]
  rw [initial_source_stack]

#guard_full_output_values initializedInitialObserver includes [initialObserver, initializedRuntime, coldInitialO]
#guard_full_output_values initializedInitialObserver_inv includes [initial_program_inv, coldInitialO_inv]
#guard_full_output_values initial_erase_client includes [initialObserver_erase]
#guard_full_output_values initial_source_stack includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT, RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl, sourceRuntime]
#guard_full_output_values initial_source_project includes [source_initial_project]
#guard_full_output_values initial_source_provenance includes [sourceRuntime_initialized, initial_cold_byte, initial_source_project, initial_source_stack]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initializedInitialObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initializedInitialObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initializedInitialObserver_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initializedInitialObserver_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_erase_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_erase_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_source_stack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_source_stack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_source_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_source_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_source_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_source_provenance
