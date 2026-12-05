-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLive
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger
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


local notation "ClientState" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual public ledger or private read callback preserves exact producer Windows. -/
theorem client_ledger_joint (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RecordSpec).Domain) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : ((RecordSpec).Range query × ClientState) × (WordState × List Entry))
    (prior : GoodHistory selectedAccept before.2) (window : PhaseWindow selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential
        policy refused serverKid bounds query).run clientBefore)).run before)) :
    GoodHistory selectedAccept result.2.2 ∧ PhaseWindow selectedAccept result.2.1.1 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp, simulateQ_map] at called
    change result ∈ support (((fun actual :
      ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State) × ClientState =>
      (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
      simulateQ (selectedService selectedAccept) ((simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
          (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore))
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P query).run clientBefore.ledger)).run clientBefore)).run before) at called
    rw [StateT.run_map] at called
    obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLowJoint.client_low_program_joint
      configuration created credential selected pairs publicKey challenge candidate selectedAccept
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore)
      _ clientBefore before actual prior window sampled
  | inr request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead.client_read_joint
      configuration created credential selected pairs publicKey challenge candidate selectedAccept
      policy refused request clientBefore before result prior window called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every adaptive original public/read program retains the actual Window at each producer occurrence. -/
theorem client_program_joint {Value : Type} (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RecordSpec Value) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : (Value × ClientState) × (WordState × List Entry))
    (prior : GoodHistory selectedAccept before.2) (window : PhaseWindow selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential
        policy refused serverKid bounds) work).run clientBefore)).run before)) :
    GoodHistory selectedAccept result.2.2 ∧ PhaseWindow selectedAccept result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; exact ⟨prior, window⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨actual, first, rest⟩ := called
    obtain ⟨good, nextWindow⟩ := client_ledger_joint configuration created credential selected pairs publicKey challenge candidate
      selectedAccept crypto policy refused serverKid bounds query clientBefore before actual prior window first
    exact ih actual.1.1 actual.1.2 actual.2 result good nextWindow rest


open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native)
local notation "Cache" => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal stopped template internally establishes the getter Window at every actual producer Accept. -/
theorem live_good {Value : Type} (selectedAccept : Nat)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RecordSpec Value)
    (native : Native (n := n) (source := source) (P := P)) (pool : RegistrationNativeSecretWordKemPool.Pool KemSK) (cache : Cache)
    (result : Bool × (WordState × List Entry))
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
        created credential publication bounds adversary)).run
      (((((native, ((pool, none), [])), cache), ⟨none, none, []⟩)), []))) :
    GoodHistory selectedAccept result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate,
    bind_pure_comp, simulateQ_map, StateT.run_map] at called
  obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  exact (client_program_joint configuration created credential selected pairs publicKey challenge candidate selectedAccept
    setup.source.crypto (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
    (some target.2.val) publication.serverKeyId bounds (adversary publication)
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial
    (((((native, ((pool, none), [])), cache), ⟨none, none, []⟩)), []) actual (by intro entry absent; simp at absent) (fun _ => rfl) sampled).1

#guard_full_output_values client_ledger_joint includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLowJoint.client_low_program_joint, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead.client_read_joint]
#guard_full_output_values client_program_joint includes [client_ledger_joint]
#guard_full_output_values live_good includes [client_program_joint, RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.client_ledger_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.client_ledger_joint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.client_program_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.client_program_joint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.live_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.live_good
