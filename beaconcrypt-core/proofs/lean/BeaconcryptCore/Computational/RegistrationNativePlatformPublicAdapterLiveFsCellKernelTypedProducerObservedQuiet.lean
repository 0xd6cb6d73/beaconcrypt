-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet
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
/-- No actual non-Accept typed callback can append a producer stamp, including any failure or private root observation. -/
theorem nonaccept_same (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (((ModelState × Receipt) × Obs) × List Entry))
    (nonaccept : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept query)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query).run before)) :
    result.2.2 = before.2 := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  subst result
  have erased : (actual.1, actual.2.1) ∈ support ((actualTyped query).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate exposed query before.1, support_map, Set.mem_image]
    exact ⟨actual, reached, rfl⟩
  have unchanged : actual.2.1.2.retained = before.1.1.2.retained :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.program_no_retain modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)
      (RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_retain setup checks RegistrationNativeConcreteCodec.wire query nonaccept)
      before.1.1 actual.2.1 actual.1 erased
  simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions, unchanged]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A refused, failed, or diverging actual Accept cannot create a producer stamp. -/
theorem failed_accept_same (packet : registration.InitPacket)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RustM (Option Nat)) (after : ((ModelState × Receipt) × Obs) × List Entry)
    (failed : ¬ ∃ handle, reply = .ok (some handle))
    (called : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed (.inr (.accept packet))).run before)) :
    after.2 = before.2 := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have replyEq : actual.1 = reply := by simpa using (congrArg Prod.fst same).symm
  have erased : (reply, actual.2.1) ∈ support ((actualTyped (.inr (.accept packet))).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate exposed (.inr (.accept packet)) before.1, support_map, Set.mem_image]
    exact ⟨actual, reached, by simp [Prod.map_def, replyEq]⟩
  have unchanged : actual.2.1.2.retained = before.1.1.2.retained :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_failure modelService checks packet reply failed
      before.1.1 actual.2.1 (by simpa [RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler] using erased)
  have recorded := congrArg (fun value => value.2.2) same
  simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions, unchanged] using recorded


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual observed Accept either records nothing or appends exactly its returned handle and this callback's prestate counter. -/
theorem accept_shape (packet : registration.InitPacket)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RustM (Option Nat)) (after : ((ModelState × Receipt) × Obs) × List Entry)
    (called : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed (.inr (.accept packet))).run before)) :
    after.2 = before.2 ∨ ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding,
      after.2 = before.2 ++ [⟨binding, before.1.1.1.1.1.1.parsedAccepts⟩] ∧ reply = .ok (some binding.handle) := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have replyEq : actual.1 = reply := by simpa using (congrArg Prod.fst same).symm
  have erased : (reply, actual.2.1) ∈ support ((actualTyped (.inr (.accept packet))).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate exposed (.inr (.accept packet)) before.1, support_map, Set.mem_image]
    exact ⟨actual, reached, by simp [Prod.map_def, replyEq]⟩
  have shape := RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_shape modelService checks packet reply
    before.1.1 actual.2.1 (by simpa [RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler] using erased)
  have recorded := congrArg (fun value => value.2.2) same
  rcases shape with unchanged | ⟨binding, appended, returned⟩
  · left
    simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions, unchanged] using recorded
  · right
    refine ⟨binding, ?_, returned⟩
    simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions_single _ _ _ _ appended] using recorded


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual typed callback either leaves the producer history unchanged or records one actual Accept at its own prestate counter. -/
theorem callback_shape (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (((ModelState × Receipt) × Obs) × List Entry))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query).run before)) :
    result.2.2 = before.2 ∨ ∃ packet binding, query = .inr (.accept packet) ∧
      result.2.2 = before.2 ++ [⟨binding, before.1.1.1.1.1.1.parsedAccepts⟩] := by
  by_cases quiet : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept query
  · exact Or.inl (nonaccept_same configuration created credential selected pairs publicKey challenge candidate exposed query before result quiet called)
  · cases query with
    | inl coin => exact False.elim (quiet trivial)
    | inr command => cases command with
      | accept packet =>
        rcases accept_shape configuration created credential selected pairs publicKey challenge candidate exposed packet before result.1 result.2 called with same | ⟨binding, appended, returned⟩
        · exact Or.inl same
        · exact Or.inr ⟨packet, binding, rfl, appended⟩
      | _ => exact False.elim (quiet trivial)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An adaptive typed program containing no Accept callback cannot add a producer stamp. -/
theorem program_nonaccept {Value : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : ((ModelState × Receipt) × Obs) × List Entry) (result : Value × (((ModelState × Receipt) × Obs) × List Entry))
    (quiet : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed) work).run before)) :
    result.2.2 = before.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    exact (ih reply middle result (quiet.2 reply) rest).trans
      (nonaccept_same configuration created credential selected pairs publicKey challenge candidate exposed query before (reply, middle) quiet.1 first)

#guard_full_output_values nonaccept_same includes [RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.program_no_retain, RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_retain]
#guard_full_output_values failed_accept_same includes [RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_failure]
#guard_full_output_values accept_shape includes [RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_shape]
#guard_full_output_values callback_shape includes [nonaccept_same, accept_shape]
#guard_full_output_values program_nonaccept includes [nonaccept_same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.nonaccept_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.nonaccept_same
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.failed_accept_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.failed_accept_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.accept_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.accept_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.callback_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.callback_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.program_nonaccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet.program_nonaccept
