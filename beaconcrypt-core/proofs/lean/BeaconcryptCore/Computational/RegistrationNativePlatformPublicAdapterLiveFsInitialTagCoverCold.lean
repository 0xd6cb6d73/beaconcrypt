-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup
/-! Initialize the actual initial-client producer state from the same physical Ready. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (ProductWordInv GhostInv)
variable {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)
local notation "WordBase" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase (T := Native) (KemSK := KemSK)
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "Tagged" => ((ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry) × (Nat → Option Message)

/-- The full cold producer state, including its actual cache/root map and empty private tag table. -/
def coldProduct (wordBase : WordBase) (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) : Tagged :=
  (((((wordBase.1, (wordBase.2, [])),
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])),
    ⟨none, none, []⟩), []), fun _ => none)

/-- Empty actual Server sessions initialize all producer and private-tag invariant conjuncts. -/
theorem product_cold {I : Type} {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wordBase : WordBase) (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (empty : wordBase.1.1.server.sessions = []) :
    ProductWordInv (setup := setup) (coldProduct wordBase cache roots) := by
  refine ⟨⟨RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.cold
    setup.hmac wordBase cache roots empty, ?_, rfl⟩, ?_⟩
  · constructor
    · intro root pending _fixed
      cases pending
    · intro binding member
      cases member
  · intro handle
    rfl
section Startup
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {I R Error : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract generator view setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))

include objects serverEd ml in
/-- The SAME supported physical startup and returned Ready supply the producer cold condition internally. -/
theorem physical_product_cold (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    ProductWordInv (setup := setup) (coldProduct
      ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots) := by
  apply product_cold setup
  change ready.initial.state.server.sessions = []
  exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold
    (setup := setup) (generator := generator) (view := view) (views := views) (objects := objects) (ensureInit := ensureInit)
    (serverEd := serverEd) (ml := ml)
    previous identityIndex identifier rng packet ready returned).1
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (productWord)
variable {E : Type} {checks : PqxdhServerAuthExperiment.Checks}
variable [primitives : AdapterSealPrimitive.Operations] [PublicWrapperPlatform.Allocator]
variable [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (budget : PqxdhDeploymentInterface.Budget)

include objects serverEd ml in
/-- The actual physical startup internally initializes producer-backed captured tags for every initial program. -/
theorem physical_product_program (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (candidate : MlKemSharedSecret) (refused : Option Nat) (bit : Bool)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (result : Value × (StateGI RootT source KemSK × Tagged))
    (called : result ∈ support ((simulateQ (stack (initialG lastOf refused bit)
      (productWord configuration budget ready target prepared candidate)) work).run
      (initialClientGI, coldProduct
        ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots))) :
    ProductWordInv (setup := setup) result.2.2 ∧ DispatchTags result.2.1 result.2.2.1.2 := by
  exact initial_product_initialized configuration budget ready target prepared candidate refused bit work _ result
    (physical_product_cold (setup := setup) (generator := generator) (view := view) (views := views)
      (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
      previous identityIndex identifier rng packet ready returned roots) called
#guard_full_output_values coldProduct includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold]
#guard_full_output_values product_cold includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.cold]
#guard_full_output_values physical_product_cold includes [product_cold, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold]
#guard_full_output_values physical_product_program includes [initial_product_initialized, physical_product_cold]
end Startup
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.coldProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.coldProduct

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.product_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.product_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_product_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_product_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_product_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_product_program
