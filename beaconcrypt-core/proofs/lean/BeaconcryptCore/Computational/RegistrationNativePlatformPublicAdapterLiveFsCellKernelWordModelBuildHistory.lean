-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual typed Build keeps the observer and descriptor invariants while consuming the literal one-use reference. -/
theorem build_history (handle : Nat) (application : Option (Slice U8)) (reply : RustM (Option (U64 × Pqxdh.Bytes)))
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before.1)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) before.2)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered before.2.retained store)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.2.1 store)
    (initial : before.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.2.1.roots render store)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire (.inr (.build handle application)))).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac after.1 ∧
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) after.2 ∧
    ∃ (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
      (nextRender : RegistrationServerRootCompiler.Local n → RegistrationServerRootCompiler.Local n),
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered after.2.retained next ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.1.2.1 next ∧
      after.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore after.1.2.1.roots nextRender next := by
  let work := RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks RegistrationNativeConcreteCodec.wire (.inr (.build handle application))
  have inv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program setup ambient selected pairs publicKey challenge candidate exposed work before (reply, after) prior called
  have desc := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program
    (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) modelService work before descriptors
    (RegistrationNativePlatformPublicAdapterArchivalWordAdmission.query_admitted setup checks RegistrationNativeConcreteCodec.wire (.inr (.build handle application))) (reply, after) called
  have erased : (reply, after.1) ∈ support ((simulateQ modelService work).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase modelService work before, support_map, Set.mem_image]
    exact ⟨(reply, after), called, rfl⟩
  let observe : RustM (Option (U64 × alloc.vec.Vec U8)) → RustM (Option (U64 × Pqxdh.Bytes)) := fun value => do
    let optional ← value
    .ok (optional.map fun entry => (entry.1, TranscriptAuthParts.absSlice entry.2))
  change (reply, after.1) ∈ support ((simulateQ modelService
    (observe <$> (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inr (.build handle application))))))).run before.1) at erased
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map, Set.mem_image] at erased
  obtain ⟨⟨nativeReply, middle⟩, actual, same⟩ := erased
  simp only [Prod.mk.injEq] at same
  obtain ⟨_, sameState⟩ := same
  have source := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume.model_build_roster_consumed
    configuration created credential selected pairs publicKey challenge candidate exposed render store handle application before.1 middle initial referenced nativeReply actual
  obtain ⟨next, consumed, nextReferenced, nextServer⟩ := source
  subst middle
  have survived := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.take before.2.retained store next handle covered consumed
  have history : ∀ binding, binding ∈ before.2.retained → binding ∈ after.2.retained := by
    intro binding present
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps modelService work before binding present (reply, after) called
  have coveredNext := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.keep before.2.retained after.2.retained next next survived history rfl
  exact ⟨inv, desc, next, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal, coveredNext, nextReferenced, nextServer⟩


#guard_full_output_values build_history includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume.model_build_roster_consumed, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.take, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory.build_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory.build_history
