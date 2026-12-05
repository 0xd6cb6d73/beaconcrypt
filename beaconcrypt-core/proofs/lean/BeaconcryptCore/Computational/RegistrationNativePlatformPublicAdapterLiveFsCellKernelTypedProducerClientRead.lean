-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLowJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordReadWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead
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



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)



local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential selected pairs publicKey challenge candidate


open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (PhaseWindow)
local notation "GoodHistory" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n) configuration created credential selected pairs publicKey challenge candidate


private def ReadRoute : (Indexed).Domain → Prop
  | .inl (.inr (.inl _)) => True
  | .inr _ => True
  | _ => False


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem read_query_same (selectedAccept : Nat) (query : (Indexed).Domain) (allowed : ReadRoute query)
    (before : WordState × List Entry) (result : (Indexed).Range query × (WordState × List Entry))
    (called : result ∈ support ((selectedService selectedAccept query).run before)) : result.2.2 = before.2 := by
  rcases query with ((low | (get | post)) | handle)
  · exact False.elim allowed
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.nonlow_same configuration created credential
      selected pairs publicKey challenge candidate _ (.inl get) before result called
  · exact False.elim allowed
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same configuration created credential
      selected pairs publicKey challenge candidate _ handle before result called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem read_program_same {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value)
    (before : WordState × List Entry) (result : Value × (WordState × List Entry))
    (quiet : work.AllQueriesSatisfy (ReadRoute (n := n) (source := source) (KemSK := KemSK)))
    (called : result ∈ support ((simulateQ (selectedService selectedAccept) work).run before)) : result.2.2 = before.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    exact (ih reply middle result (quiet.2 reply) rest).trans
      (read_query_same configuration created credential selected pairs publicKey challenge candidate selectedAccept query quiet.1 before (reply, middle) first)

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem answer_read_route (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (opening : RegistrationNativeKemServerState.State n source) :
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer (KemSK := KemSK)
      created credential refused request opening).AllQueriesSatisfy
      (ReadRoute (n := n) (source := source) (KemSK := KemSK)) := by
  cases request
  all_goals try exact allQueriesSatisfy_pure _ _
  case beacon index field =>
    cases field
    all_goals try exact allQueriesSatisfy_pure _ _
    case kem =>
      cases found : opening.beacons[index]?
      all_goals simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, found,
        allQueriesSatisfy_pure]
      case some owner =>
        by_cases live : RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner = true
        all_goals simp only [live, ite_true, Bool.false_eq_true, ite_false, allQueriesSatisfy_pure]
        by_cases denied : refused = some owner.kemHandle
        all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem, denied,
          allQueriesSatisfy_def, isQueryBound_map_iff, isQueryBound_query_iff, ReadRoute]


omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem client_read_route
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) :
    ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead
      created credential policy refused request).run clientBefore).AllQueriesSatisfy
      (ReadRoute (n := n) (source := source) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead, StateT.run]
  apply allQueriesSatisfy_bind (by simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient, ReadRoute])
  intro opening
  by_cases stopped : policy clientBefore.ledger.ledger.transcript opening request = true
  · simpa only [stopped, ite_true] using (allQueriesSatisfy_pure (none, { clientBefore with flag := true })
      (ReadRoute (n := n) (source := source) (KemSK := KemSK)))
  · simpa only [stopped, Bool.false_eq_true, ite_false] using
      (allQueriesSatisfy_bind (answer_read_route created credential refused request opening)
        (fun reply => allQueriesSatisfy_pure
          (reply, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead request reply clientBefore)
          (ReadRoute (n := n) (source := source) (KemSK := KemSK))))



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual private reads preserve all producer records and the real source getter Window. -/
theorem client_read_joint (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (prior : GoodHistory selectedAccept before.2) (window : PhaseWindow selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential policy refused request).run clientBefore)).run before)) :
    GoodHistory selectedAccept result.2.2 ∧ PhaseWindow selectedAccept result.2.1.1 := by
  constructor
  · rw [read_program_same configuration created credential selected pairs publicKey challenge candidate selectedAccept _ before result
      (client_read_route created credential policy refused request clientBefore) called]
    exact prior
  · have erased : (result.1, result.2.1.1) ∈ support ((simulateQ (fun query => simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query))
        ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential policy refused request).run clientBefore)).run before.1.1) := by
      rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase configuration created credential
        selected pairs publicKey challenge candidate selectedAccept _ before, support_map, Set.mem_image]
      exact ⟨result, called, rfl⟩
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_read_window
      setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
      configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) selectedAccept
      policy refused request clientBefore before.1.1 (result.1, result.2.1.1) window erased

#guard_full_output_values client_read_joint includes [read_program_same, client_read_route, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_read_window]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead.client_read_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead.client_read_joint
