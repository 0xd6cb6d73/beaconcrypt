-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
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
/-- The literal original ledger Build obtains its permanent producer receipt from that same actual Low callback. -/
theorem client_ledger_build_ciphertext (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : Nat) (application : Option (Slice U8)) (response : PqxdhServerRegistrationPublication.Response)
    (clientBefore clientAfter : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before after : WordState × List Entry)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (called : ((some response, clientAfter), after) ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
        (.inl (.inl (.inr (.build handle application))))).run clientBefore)).run before)) :
    BuiltFrom before.2 handle response := by
  rw [build_source] at called
  simp only [simulateQ_map, StateT.run_map] at called
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have returned : actual.1.1 = some response := (congrArg (fun result => result.1.1) same).symm
  exact client_low_build_ciphertext configuration created credential selected pairs publicKey challenge candidate
    selectedAccept none handle application response clientBefore actual.1.2 before actual.2 prior
    (by simpa only [← returned, Prod.mk.eta] using reached)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual original public callback preserves the permanent first-successful-Build receipt. -/
theorem client_public_buildHistory (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) clientBefore before)
    (consistent : RegistrationNativeLedger.Consistent clientBefore.ledger)
    (prior : BuildHistory clientBefore.ledger.ledger.transcript before.2)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
        (.inl query)).run clientBefore)).run before)) :
    BuildHistory result.1.2.ledger.ledger.transcript result.2.2 := by
  obtain ⟨_consistent, reply, replyEq, traceEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace
      (selectedService selectedAccept) crypto created credential policy refused serverKid bounds query clientBefore before result consistent called
  obtain ⟨suffix, entriesEq⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_suffix
    configuration created credential selected pairs publicKey challenge candidate selectedAccept
    ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
      (.inl query)).run clientBefore) before result called
  have kept : ∀ entry, entry ∈ before.2 → entry ∈ result.2.2 := by
    intro entry present
    rw [entriesEq]
    exact List.mem_append_left suffix present
  rw [traceEq]
  apply buildHistory_append _ _ _ _ prior kept
  intro handle response found
  rcases query with (coin | command) | secrecy
  · simp [PqxdhDeploymentTranscript.buildOf, RegistrationNativeInterface.Entry.erase,
      RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore] at found
  · cases command with
    | build ownHandle application =>
      simp only [PqxdhDeploymentTranscript.buildOf, RegistrationNativeInterface.Entry.erase,
        RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativeInterface.eraseCommand, List.findSome?_cons, List.findSome?_nil] at found
      cases reply with
      | none => simp at found
      | some published =>
        simp only at found
        split_ifs at found with sameHandle
        · subst ownHandle
          have sameResponse : published = response := Option.some.inj found
          subst published
          have actualReturn : result.1.1 = some response := by
            exact replyEq
          have built := client_ledger_build_ciphertext configuration created credential selected pairs publicKey challenge candidate
            selectedAccept crypto policy refused serverKid bounds handle application response clientBefore result.1.2 before result.2 roots.1
            (by simpa only [← actualReturn, Prod.mk.eta] using called)
          exact builtFrom_keep before.2 result.2.2 handle response kept built
    | create _ _ _ | bundle _ | accept _ | finish _ _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ =>
      simp [PqxdhDeploymentTranscript.buildOf, RegistrationNativeInterface.Entry.erase,
        RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativeInterface.eraseCommand] at found
  · cases secrecy <;>
      simp [PqxdhDeploymentTranscript.buildOf, RegistrationNativeInterface.Entry.erase,
        RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy] at found

local notation "ClientState" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P
local notation "RootsInvariant" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup)
local notation "OriginalHistory" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant (KemSK := KemSK)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Original private reads preserve the permanent Build receipt while original public calls extend it. -/
theorem client_ledger_buildHistory (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RecordSpec).Domain) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : ((RecordSpec).Range query × ClientState) × (WordState × List Entry))
    (roots : RootsInvariant clientBefore before) (consistent : RegistrationNativeLedger.Consistent clientBefore.ledger)
    (prior : BuildHistory clientBefore.ledger.ledger.transcript before.2)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds query).run clientBefore)).run before)) :
    BuildHistory result.1.2.ledger.ledger.transcript result.2.2 := by
  cases query with
  | inl query =>
    exact client_public_buildHistory configuration created credential selected pairs publicKey challenge candidate
      selectedAccept crypto policy refused serverKid bounds query clientBefore before result roots consistent prior called
  | inr request =>
    have framed := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_frame
      configuration created credential selected pairs publicKey challenge candidate selectedAccept policy refused request clientBefore before result called
    have ledger := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_ledger
      configuration created credential selected pairs publicKey challenge candidate selectedAccept policy refused request clientBefore before result called
    simpa only [ledger, framed.1] using prior

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The full actual adaptive original client preserves the permanent successful Build receipt from the same reached source invariants. -/
theorem client_program_buildHistory {Value : Type} (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RecordSpec Value) (clientBefore : ClientState) (before : WordState × List Entry)
    (result : (Value × ClientState) × (WordState × List Entry))
    (roots : RootsInvariant clientBefore before) (prior : OriginalHistory clientBefore before)
    (builds : BuildHistory clientBefore.ledger.ledger.transcript before.2)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds) work).run clientBefore)).run before)) :
    BuildHistory result.1.2.ledger.ledger.transcript result.2.2 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact builds
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨actual, first, rest⟩ := called
    exact ih actual.1.1 actual.1.2 actual.2 result
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger.client_ledger configuration created credential
        selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid bounds query clientBefore before actual roots first)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_ledger configuration created credential
        selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid bounds query clientBefore before actual roots prior first)
      (client_ledger_buildHistory configuration created credential selected pairs publicKey challenge candidate
        selectedAccept crypto policy refused serverKid bounds query clientBefore before actual roots prior.1 builds first) rest

#guard_full_output_values client_ledger_build_ciphertext includes [build_source, client_low_build_ciphertext]
#guard_full_output_values client_public_buildHistory includes [client_ledger_build_ciphertext, buildHistory_append,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_suffix,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLedgerTrace.interpreted_trace]
#guard_full_output_values client_ledger_buildHistory includes [client_public_buildHistory,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_frame,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_ledger]
#guard_full_output_values client_program_buildHistory includes [client_ledger_buildHistory,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLedger.client_ledger,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_ledger]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_ledger_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_ledger_build_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_public_buildHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_public_buildHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_ledger_buildHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_ledger_buildHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_program_buildHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.client_program_buildHistory
