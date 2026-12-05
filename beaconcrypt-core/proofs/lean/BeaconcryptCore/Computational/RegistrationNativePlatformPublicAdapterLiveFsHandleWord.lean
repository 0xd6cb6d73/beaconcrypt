-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordAssembly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInitialized
/-! The concrete live handle client runs the actual public adversary over the promoted ledger and opaque Word service from its source constructor output. This client has no selected-root byte parameter. The byte comparison remains the fixed promoted expansion and pin service; its conditional layer contracts are discharged by later work. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open PqxdhSecretInputKdf (RootOutput)
section Client
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [AdapterServerConstructorPrimitive.Standard]

/-- The successful source constructor supplies the actual Server identity and owned signing credential used by every native callback. -/
def initializedRuntime (cfg : Runtime n source P KemSK E base)
    (initial : RegistrationNativeExperiment.Initial n KemSK source) : Runtime n source P KemSK E base :=
  { cfg with created := initial.created, credential := initial.credential }

/-- The actual public adversary runs over the original ledger and concrete opaque Word handler from the source constructor's cold state. -/
noncomputable def handleClient (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    OracleComp CellSpec (Value × (StateG Handle source KemSK × StateH n source P KemSK)) :=
  (simulateQ (stack
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto
      ready.initial.public.serverKeyId bounds (some target.2.val))
    (wordH (initializedRuntime cfg ready.initial) rootIndex target))
    (adversary ready.initial.public)).run
      (initialClientH, cold (RegistrationNativeKemServerState.project ready.initial.state, previous))

/-- The literal byte comparison uses the same source constructor, adversary publication and original empty private caches. -/
noncomputable def byteClient (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (root : RootOutput)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    ProbComp (Value × (StateG ratchet.RatchetChain source KemSK × StateB n source P KemSK)) :=
  (simulateQ (stack
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastFixed cfg.setup.source.crypto
      ready.initial.public.serverKeyId bounds (some target.2.val))
    (wordB (initializedRuntime cfg ready.initial) rootIndex target root))
    (adversary ready.initial.public)).run
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.proj1
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial (n := n)),
       RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
         (RegistrationNativeKemServerState.project ready.initial.state, previous), (∅, 0))

end Client
#guard_full_output_values handleClient includes [
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG, wordH, cold, initializedRuntime]
#guard_full_output_values handleClient excludes [CellService.realize, renderNative, renderKernel]
#guard_full_output_values byteClient includes [wordB,
  RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.byteClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.byteClient
