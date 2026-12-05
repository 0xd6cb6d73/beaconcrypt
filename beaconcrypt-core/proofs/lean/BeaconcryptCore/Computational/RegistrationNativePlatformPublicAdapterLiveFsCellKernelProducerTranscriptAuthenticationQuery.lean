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
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState
/-! Every actual model-service authentication check is derived at its same successful source leaf and preserved by the concrete private receipt interpreter through adaptive Word continuations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery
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


local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual model-service query discharges the local receipt authentication check internally. -/
theorem query_authenticated (query : (WordSpec).Domain) (before after : ModelState)
    (reply : (WordSpec).Range query) (called : (reply, after) ∈ support ((modelService query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Authenticated setup.source.crypto query reply := by
  rcases query with (native | current) | other
  · trivial
  · cases current <;> try trivial
    rename_i pin packet
    cases reply with
    | fail error => trivial
    | div => trivial
    | ok value =>
      rcases value with ⟨events, acceptance⟩
      cases acceptance <;> try trivial
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource.authenticated
        configuration created credential selected pairs publicKey challenge candidate exposed pin packet before after events _ called
  · trivial
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual receipt interpreter preserves verified contexts through the same query reply and complete source poststate. -/
theorem retained_query (query : (WordSpec).Domain) (before : WordState)
    (result : (WordSpec).Range query × WordState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant setup.source.crypto before.2)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant setup.source.crypto result.2.2 := by
  obtain ⟨source, stepped⟩ := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported modelService query before result called
  rw [stepped]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.step_invariant
    setup.source.crypto query result.1 before.2 prior
    (query_authenticated configuration created credential selected pairs publicKey challenge candidate exposed query before.1 result.2.1 result.1 source)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Arbitrary actual Word programs preserve verified receipt contexts through every adaptive reply and failure, with the concrete authentication check derived at each leaf. -/
theorem retained_program {Value : Type} (work : OracleComp WordSpec Value) (before : WordState)
    (result : Value × WordState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant setup.source.crypto before.2)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant setup.source.crypto result.2.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
    (fun state : WordState => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant setup.source.crypto state.2)
    ?_ work before prior result called
  intro query current old reached call
  exact retained_query configuration created credential selected pairs publicKey challenge candidate exposed query current reached old call

#guard_full_output_values query_authenticated includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationSource.authenticated]
#guard_full_output_values retained_query includes [RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported, query_authenticated, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.step_invariant]
#guard_full_output_values retained_program includes [retained_query]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery.query_authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery.query_authenticated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery.retained_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery.retained_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery.retained_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationQuery.retained_program
