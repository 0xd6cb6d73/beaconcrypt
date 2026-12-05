-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverProduct
/-! The actual initial producer run projects to the unchanged uniform indexed Word run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (wordTG producer_uniform)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry

/-- The actual producer projection retains the Word/native trace and its reached uniform cache. -/
def producerProjection (state : LibState) := (state.1.1.1, state.1.1.2.1.cache)

/-- The cold product projection is exactly the original Word initialization and SAME cache. -/
theorem producer_projection_cold
    (wordBase : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase
      (T := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    producerProjection (coldProduct wordBase cache roots).1 = ((wordBase.1, (wordBase.2, [])), cache) := rfl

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

/-- The concrete per-query producer law transports the SAME complete initial program and token table. -/
theorem initial_producer_projection
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (selectedAccept : Nat)
    (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : StateGI RootT source KemSK) (before : LibState) (tags : Nat → Option Message) :
    Prod.map id (Prod.map id (Prod.map producerProjection id)) <$>
      (simulateQ (stack (initialG lastOf refused bit)
        (wordTG (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
          selected pairs publicKey challenge candidate selectedAccept)
          (fun state : LibState => state.1.1.1.2.2) created credential policy)) work).run (client, (before, tags)) =
      (simulateQ (stack (initialG lastOf refused bit)
        (wordTG (stack (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks
          (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
          selected pairs publicKey challenge selectedAccept) PqxdhCorrelatedExpandHybrid.uniformImpl)
          (fun state => state.1.2.2) created credential policy)) work).run (client, (producerProjection before, tags)) := by
  exact initial_program_transport
    (stack (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge selectedAccept) PqxdhCorrelatedExpandHybrid.uniformImpl)
    (fun state => state.1.2.2) created credential policy
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
      selected pairs publicKey challenge candidate selectedAccept)
    producerProjection (producer_uniform configuration created credential selected pairs publicKey challenge candidate selectedAccept)
    (fun state : LibState => state.1.1.1.2.2) rfl refused bit work client (before, tags)
/-- A fixed preparation's full uniform initial run is exactly the image of its actual producer run. -/
theorem initial_product_uniform
    (budget : PqxdhDeploymentInterface.Budget) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (candidate : MlKemSharedSecret)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    {Value : Type}
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value) :
    taggedUniformI configuration budget adversary previous ready target bit prepared =
      (fun point => ((point.1, (point.2.1, ((producerProjection point.2.2.1).1, point.2.2.2))),
        (producerProjection point.2.2.1).2)) <$>
      (simulateQ (stack (initialG lastOf (some target.2.val) bit)
        (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord configuration budget ready target prepared candidate))
        (adversary ready.initial.public)).run (initialClientGI, coldProduct
          ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots) := by
  have lifted := initial_client_lift
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
      target.2.val prepared.pairs prepared.publicKey prepared.challenge target.1.val)
    (fun state => state.2.2) PqxdhCorrelatedExpandHybrid.uniformImpl
    ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
    (some target.2.val) bit (adversary ready.initial.public) initialClientGI
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
    (fun _ => none) ∅
  have projected := initial_producer_projection configuration ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
    target.2.val prepared.pairs prepared.publicKey prepared.challenge candidate target.1.val
    (some target.2.val) bit (adversary ready.initial.public) initialClientGI
    (coldProduct ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots).1
    (fun _ => none)
  simp only [producer_projection_cold] at projected
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold] at lifted
  rw [← projected] at lifted
  simp only [Functor.map_map, Prod.map, id_eq, producerProjection, coldProduct,
    RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord, taggedUniformI,
    RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTaggedStack,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordT_generic] at lifted ⊢
  convert lifted using 1
  rfl
section Physical
variable [AdapterServerConstructorPrimitive.Standard]
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))

include objects serverEd ml in
/-- SAME uniform support has a SAME producer preimage with physical cold invariants and captured tags. -/
theorem physical_uniform_product_supported
    (budget : PqxdhDeploymentInterface.Budget) (previous : P)
    (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (candidate : MlKemSharedSecret) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    {Value : Type}
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (y : (Value × (StateGI RootT source KemSK × RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState
      (n := n) (source := source) (P := P) (KemSK := KemSK))) × PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (called : y ∈ support (taggedUniformI configuration budget adversary previous ready target bit prepared)) :
    ∃ point ∈ support ((simulateQ (stack (initialG lastOf (some target.2.val) bit)
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord configuration budget ready target prepared candidate))
      (adversary ready.initial.public)).run (initialClientGI, coldProduct
        ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots)),
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductWordInv (setup := setup) point.2.2 ∧
      DispatchTags y.1.2.1 point.2.2.1.2 ∧
      y = ((point.1, (point.2.1, ((producerProjection point.2.2.1).1, point.2.2.2))), (producerProjection point.2.2.1).2) := by
  rw [initial_product_uniform configuration budget previous ready target bit prepared candidate roots adversary] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  have invariant := physical_product_program (setup := setup) (generator := configuration.generator) (view := configuration.view)
    (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
    configuration budget previous identityIndex identifier rng packet ready returned target prepared candidate
    (some target.2.val) bit roots (adversary ready.initial.public) point supported
  exact ⟨point, supported, invariant.1, invariant.2, rfl⟩
#guard_full_output_values producer_projection_cold includes [coldProduct]
#guard_full_output_values initial_producer_projection includes [initial_program_transport, producer_uniform]
#guard_full_output_values initial_product_uniform includes [initial_client_lift, initial_producer_projection]
#guard_full_output_values physical_uniform_product_supported includes [initial_product_uniform, physical_product_program]
end Physical
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producerProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producerProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_projection_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_projection_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_producer_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_producer_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_uniform_product_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_uniform_product_supported
