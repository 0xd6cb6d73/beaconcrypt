-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept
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
local notation "observed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual public Accept Low adapter performs at most one typed Accept; its private producer uses the same opening source state. -/
theorem accept_low_shape (raw : Slice U8) (before : ((ModelState × Receipt) × Obs) × List Entry)
    (result : Option Nat × (((ModelState × Receipt) × Obs) × List Entry))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.accept raw)))))).run before)) :
    result.2.2 = before.2 ∨ ∃ packet binding after,
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet ∧
      (.ok (some binding.handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed (.inr (.accept packet))).run before) ∧
      result.2 = after ∧ result.2.2 = before.2 ++ [⟨binding, before.1.1.1.1.1.1.parsedAccepts⟩] := by
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter] at called
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
    simp only [parsed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact Or.inl rfl
  | some packet =>
    simp only [parsed, simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
    obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
    rcases RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.accept_shape configuration created credential
      selected pairs publicKey challenge candidate exposed packet before actual.1 actual.2 reached with unchanged | ⟨binding, appended, returned⟩
    · left
      have eq := congrArg Prod.snd same
      simpa [eq] using unchanged
    · right
      refine ⟨packet, binding, actual.2, rfl, ?_, ?_, ?_⟩
      · change (actual.1, actual.2) ∈ _ at reached
        rw [returned] at reached
        exact reached
      · exact (congrArg Prod.snd same)
      · simpa [congrArg Prod.snd same] using appended


/-- Public and private Low calls other than public Accept do not enter a typed Accept. -/
def NonAcceptLow : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Prop
  | .inl (.inr (.accept _)) => False
  | _ => True

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- The exact native and typed adapters of a non-Accept Low call contain no typed Accept query. -/
theorem typed_nonaccept (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (allowed : NonAcceptLow low) :
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low)).AllQueriesSatisfy
      RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept := by
  rcases low with (coin | command) | refused
  · simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept]
  · cases command <;> simp_all [NonAcceptLow, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept,
      map_eq_bind_pure_comp, allQueriesSatisfy_query_bind_iff]
    all_goals split <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept, allQueriesSatisfy_query_bind_iff]
  · cases refused <;> simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativeRawAdapter.adapter,
      RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The real non-Accept Low route leaves the producer history unchanged. -/
theorem nonaccept_low_same (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × (((ModelState × Receipt) × Obs) × List Entry))
    (allowed : NonAcceptLow low)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run before)) : result.2.2 = before.2 :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.program_nonaccept configuration created credential
    selected pairs publicKey challenge candidate exposed _ before result (typed_nonaccept low allowed) called

#guard_full_output_values accept_low_shape includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.accept_shape, RegistrationNativeRawAdapter.adapter]
#guard_full_output_values nonaccept_low_same includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.program_nonaccept, typed_nonaccept]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.accept_low_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.accept_low_shape
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.typed_nonaccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.typed_nonaccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.nonaccept_low_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.nonaccept_low_same
