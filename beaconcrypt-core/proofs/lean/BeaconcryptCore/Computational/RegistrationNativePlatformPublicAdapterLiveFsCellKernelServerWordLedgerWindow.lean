-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordReadWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionTemplate
/-! The actual public ledger and read controller preserve the Get-derived selected-attempt window through arbitrary adaptive source programs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
variable (selectedAccept : Nat)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root



local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
  (n := n) (source := source) (KemSK := KemSK)
local notation "indexedService" => fun query => simulateQ
  (modelService (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
  (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)


local notation "ClientState" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P

/-- Every actual ledger or read callback preserves the selected getter window. -/
theorem client_ledger_window (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RecordSpec).Domain) (clientBefore : ClientState) (before : ModelState)
    (result : ((RecordSpec).Range query × ClientState) × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ indexedService
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential
        policy refused serverKid bounds query).run clientBefore)).run before)) :
    PhaseWindow selectedAccept result.2 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp, simulateQ_map] at called
    change result ∈ support (((fun actual :
      ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State) × ClientState =>
      (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
      simulateQ indexedService ((simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
          (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore))
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P query).run clientBefore.ledger)).run clientBefore)).run before) at called
    rw [StateT.run_map] at called
    obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
    exact client_low_program_window setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore)
      _ clientBefore before actual prior sampled
  | inr request =>
    exact client_read_window setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
      policy refused request clientBefore before result prior called


/-- Any adaptive original public/read program preserves the actual source window without a query-count or template certificate. -/
theorem client_program_window {Value : Type} (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RecordSpec Value) (clientBefore : ClientState) (before : ModelState)
    (result : (Value × ClientState) × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ indexedService
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
        crypto created credential policy refused serverKid bounds) work).run clientBefore)).run before)) :
    PhaseWindow selectedAccept result.2 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using called ▸ prior
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    exact let ⟨actual, first, rest⟩ := called
      ih actual.1.1 actual.1.2 actual.2 result
        (client_ledger_window setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
          crypto policy refused serverKid bounds query clientBefore before actual prior first) rest


/-- The literal stopped template derives the source window from its actual unused-getter initialization, without an initial invariant premise. -/
theorem live_template_window {Value : Type}
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp RecordSpec Value)
    (native : Native (n := n) (source := source) (P := P))
    (pool : RegistrationNativeSecretWordKemPool.Pool KemSK) (cache : Cache)
    (result : Bool × ModelState)
    (called : result ∈ support ((simulateQ indexedService
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
        created credential publication bounds adversary)).run ((native, ((pool, none), [])), cache))) :
    PhaseWindow selectedAccept result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate,
    bind_pure_comp, simulateQ_map, StateT.run_map] at called
  obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  exact client_program_window setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
    setup.source.crypto (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
    (some target.2.val) publication.serverKeyId bounds (adversary publication)
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial
    ((native, ((pool, none), [])), cache) actual (fun _ => rfl) sampled

#guard_full_output_values client_ledger_window includes [client_low_program_window, client_read_window,
  RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler]
#guard_full_output_values client_program_window includes [client_ledger_window]
#guard_full_output_values live_template_window includes [client_program_window,
  RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate includes [
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial,
  RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision,
  RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_ledger_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_ledger_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_program_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_program_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.live_template_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.live_template_window
