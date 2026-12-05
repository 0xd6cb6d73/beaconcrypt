-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
/-! Actual adaptive typed callbacks preserve the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory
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

/-- The private memo, admitted receipt descriptors, and native Server all share one retained reference roster. -/
def Aligned (hmac : PqxdhSecretInputKdf.HmacSha512) (current : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant hmac current.1 ∧
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
    (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) current.2 ∧
  ∃ (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
    (render : RegistrationServerRootCompiler.Local n → RegistrationServerRootCompiler.Local n),
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered current.2.retained store ∧
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced current.1.2.1 store ∧
    current.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore current.1.2.1.roots render store

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- Empty native sessions and empty private histories establish the alignment from the literal initial state. -/
theorem cold (hmac : PqxdhSecretInputKdf.HmacSha512)
    (wordBase : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase
      (T := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (empty : wordBase.1.1.server.sessions = []) :
    Aligned hmac (((wordBase.1, (wordBase.2, [])), (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩) := by
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.cold hmac wordBase cache roots,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_empty _, ?_⟩
  let native := wordBase.1.1.server
  let store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n) :=
    ⟨native.control, native.pin, native.consumed, [], native.world⟩
  refine ⟨store, id, ?_, ?_, ?_⟩
  · intro handle ready found
    simp [store] at found
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced, store]
  · cases h : wordBase.1.1.server with
    | mk control pin consumed sessions world =>
      simp only [h] at empty
      simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, store, native, h, empty]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every literal typed callback preserves the complete private reference/native Server invariant. -/
theorem query_aligned (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query)
    (prior : Aligned setup.hmac before)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)).run before)) :
    Aligned setup.hmac after := by
  obtain ⟨inv, desc, store, render, covered, refs, native⟩ := prior
  by_cases allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.NonRoster query
  · have frame : ∀ result ∈ support ((simulateQ modelService (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)).run before.1),
        result.2.1.1.1.server.sessions = before.1.1.1.1.server.sessions := by
      intro result reached
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.typed_callback_sessions
        setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
        configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
        selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
        RegistrationNativeConcreteCodec.wire query before.1 result allowed reached
    obtain ⟨nextInv, nextDesc, next, nextCovered, nextRefs, nextNative⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history
      configuration created credential selected pairs publicKey challenge candidate exposed _ before after reply render store inv desc
      (RegistrationNativePlatformPublicAdapterArchivalWordAdmission.query_admitted setup checks RegistrationNativeConcreteCodec.wire query) covered refs native frame called
    exact ⟨nextInv, nextDesc, next, id, nextCovered, nextRefs, nextNative⟩
  · cases query with
    | inl coin => exact False.elim (allowed trivial)
    | inr command =>
      cases command with
      | accept packet =>
        obtain ⟨nextInv, nextDesc, next, nextRender, nextCovered, nextRefs, nextNative, _⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory.typedAccept_history
          configuration created credential selected pairs publicKey challenge candidate exposed packet reply before after render store inv desc covered refs native called
        exact ⟨nextInv, nextDesc, next, nextRender, nextCovered, nextRefs, nextNative⟩
      | build handle application =>
        exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory.build_history
          configuration created credential selected pairs publicKey challenge candidate exposed handle application reply before after render store inv desc covered refs native called
      | _ => exact False.elim (allowed trivial)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Any adaptive typed-client program preserves the same maintained private invariant. -/
theorem program_aligned {Value : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : Aligned setup.hmac before)
    (result : Value × (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)) work).run before)) :
    Aligned setup.hmac result.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))
    (Aligned setup.hmac) ?_ work before prior result called
  intro query current inv reached step
  exact query_aligned configuration created credential selected pairs publicKey challenge candidate exposed query current reached.2 reached.1 inv step


#guard_full_output_values query_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.typed_callback_sessions, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory.typedAccept_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildHistory.build_history, RegistrationNativePlatformPublicAdapterArchivalWordAdmission.query_admitted]
#guard_full_output_values program_aligned includes [query_aligned]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.query_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.query_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.program_aligned
