-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet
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


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual adaptive non-Accept Low programs preserve producer chronology and every reached source/client invariant. -/
theorem program_quiet {Value : Type} (selectedAccept : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (Value × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow scope) work).run clientBefore)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) result.1.2 result.2 ∧
      result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact ⟨prior, rfl, rfl, rfl⟩
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, first, tail⟩ := called
    have invariant := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.client_low_invariant
      configuration created credential selected pairs publicKey challenge candidate selectedAccept scope query clientBefore before middle prior first
    have quiet := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet
      configuration created credential selected pairs publicKey challenge candidate selectedAccept scope query clientBefore before middle allowed.1 prior.1 first
    have continued := ih middle.1.1 middle.1.2 middle.2 result (allowed.2 middle.1.1) invariant tail
    exact ⟨continued.1, continued.2.1.trans quiet.1, continued.2.2.1.trans quiet.2.1, continued.2.2.2.trans quiet.2.2⟩

#guard_full_output_values program_quiet includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.client_low_invariant]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet.program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientProgramQuiet.program_quiet
