-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))



local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "WordState" => (ModelState × Receipt)


local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
noncomputable def observedSwapped : QueryImpl WordSpec (StateT (Obs × WordState) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      ((RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord query).run before.1)).run before.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal Word observer factors through the same observation state and source service. -/
theorem word_program {Value : Type} (work : OracleComp WordSpec Value) (observation : Obs) (before : WordState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord work).run observation)).run before =
    (fun result => ((result.1, result.2.1), result.2.2)) <$>
      (simulateQ (observedSwapped configuration created credential selected pairs publicKey challenge candidate exposed) work).run (observation, before) := by
  apply simulateQ_StateT_StateT_compose RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
    (observedSwapped configuration created credential selected pairs publicKey challenge candidate exposed)
  intro query observation native
  simp only [observedSwapped, StateT.run, Functor.map_map]
  change _ = id <$> _
  rw [id_map]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- One typed callback gives the same actual observation and backend in either state order. -/
theorem typed_query (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : Obs × WordState) :
    Prod.map id Prod.swap <$>
      (simulateQ (observedSwapped configuration created credential selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)).run before =
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed query).run (before.2, before.1) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped
  simp only [StateT.run]
  have eq := word_program configuration created credential selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query) before.1 before.2
  simp only [StateT.run] at eq
  rw [eq]
  simp only [Functor.map_map, Prod.map_def]
  congr 1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Adaptive typed programs preserve the exact Word observations while swapping only private state coordinates. -/
theorem typed_program {Value : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : Obs × WordState) :
    Prod.map id Prod.swap <$>
      (simulateQ (fun query => simulateQ (observedSwapped configuration created credential selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)) work).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed) work).run (before.2, before.1) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.swap _ work before
  intro query current
  exact typed_query configuration created credential selected pairs publicKey challenge candidate exposed query current


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal observed Low callback is the same typed interpreter with the actual observation kept in private state. -/
theorem low_source (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : WordState) (observation : Obs) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run observation)).run before =
    (fun result => ((result.1, result.2.2), result.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed)
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
          (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run (before, observation) := by
  rw [word_program configuration created credential selected pairs publicKey challenge candidate exposed]
  let typed := simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low)
  change (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (simulateQ (observedSwapped configuration created credential selected pairs publicKey challenge candidate exposed)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire) typed)).run (observation, before) = _
  rw [← QueryImpl.simulateQ_compose]
  have coupled := typed_program configuration created credential selected pairs publicKey challenge candidate exposed typed (observation, before)
  have h := congrArg (Functor.map (fun result => ((result.1, result.2.2), result.2.1))) coupled
  simp only [Functor.map_map, Prod.map_def, id_eq] at h
  convert h using 1; all_goals rfl

#guard_full_output_values low_source includes [word_program, typed_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.observedSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.observedSwapped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.word_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.word_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.typed_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.typed_query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.typed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.typed_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.low_source
