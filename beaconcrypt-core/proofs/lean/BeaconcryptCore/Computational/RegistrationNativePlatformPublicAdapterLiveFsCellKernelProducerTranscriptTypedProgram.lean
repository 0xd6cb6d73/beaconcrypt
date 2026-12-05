-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
private theorem allocation_nonaccept (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept query) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.allocation query reply = none := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> first | rfl | exact False.elim allowed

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
/-- The actual monitored typed query preserves its maintained private reference roster. -/
theorem query_aligned (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac after.1.1 := by
  have observation : (reply, after.1) ∈ support ((observed query).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_erase
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query before, support_map, Set.mem_image]
    exact ⟨(reply, after), called, rfl⟩
  have receipts : (reply, after.1.1) ∈ support ((actualTyped query).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate exposed query before.1, support_map, Set.mem_image]
    exact ⟨(reply, after.1), observation, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.query_aligned
    configuration created credential selected pairs publicKey challenge candidate exposed query before.1.1 after.1.1 reply prior receipts

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every supported non-Accept typed program keeps allocation positions while retaining its actual adaptive backend and reference alignment. -/
theorem program_nonaccept_length {Value : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (result : Value × ((((ModelState × Receipt) × Obs) × List Entry)))
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac result.2.1.1 ∧
      result.2.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact ⟨prior, rfl⟩
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, first, tail⟩ := called
    have aligned := query_aligned configuration created credential selected pairs publicKey challenge candidate exposed
      query before middle.2 middle.1 prior first
    have length := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.typed_length
      configuration created credential selected pairs publicKey challenge candidate exposed query before middle.2 middle.1 prior first).1
    simp only [allocation_nonaccept query middle.1 allowed.1, Option.isSome_none, Bool.toNat_false, Nat.add_zero] at length
    have continued := ih middle.1 middle.2 result (allowed.2 middle.1) aligned tail
    exact ⟨continued.1, continued.2.trans length⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The concrete non-Accept Low adapter keeps all allocation positions through its actual typed subprogram. -/
theorem low_nonaccept_length (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow low)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac after.1.1 ∧
      after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length :=
  program_nonaccept_length configuration created credential selected pairs publicKey challenge candidate exposed _ before (reply, after)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.typed_nonaccept low allowed) prior called

#guard_full_output_values query_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.query_aligned]
#guard_full_output_values program_nonaccept_length includes [query_aligned, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.typed_length]
#guard_full_output_values low_nonaccept_length includes [program_nonaccept_length, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.typed_nonaccept]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.query_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.query_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.program_nonaccept_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.program_nonaccept_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.low_nonaccept_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.low_nonaccept_length
