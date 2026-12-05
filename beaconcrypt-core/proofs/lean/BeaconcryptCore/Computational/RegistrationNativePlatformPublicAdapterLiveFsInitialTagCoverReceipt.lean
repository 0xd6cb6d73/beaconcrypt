-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverCount
/-! The actual initial designation transcript records the SAME Accept producer entries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "Model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "LibState" => (Model × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) ×
  List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service (n := n)
  configuration created credential selected pairs publicKey challenge candidate
local notation "Lower" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "History" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History
local notation "wire" => RegistrationNativeConcreteCodec.wire
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

/-- The SAME low Accept extends any locally related transcript; no lower-ledger equality is assumed. -/
theorem low_accept_history_at (selectedAccept : Nat) (raw : Slice U8)
    (client : Lower) (before : LibState)
    (result : (Option Nat × Lower) × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (history : History wire transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl (.inr (.accept raw)))).run client)).run before)) :
    History wire (transcript ++ [⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))), result.1.1⟩])
      result.2.2 result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  have facts := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts.query_facts
    configuration created credential selected pairs publicKey challenge candidate selectedAccept none
    (.inl (.inr (.accept raw))) client before result prior called
  have counted : result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts +
      (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw)).isSome.toNat := by
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_increment,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_increment,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand] using facts.1
  have allocated : result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length +
      result.1.1.isSome.toNat := facts.2.1
  rcases result with ⟨⟨reply, nextClient⟩, after⟩
  cases reply with
  | none =>
    have same := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAcceptNone.nohandle_same
      configuration created credential selected pairs publicKey challenge candidate selectedAccept none raw
      client nextClient before after called
    have extended := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_none
      wire transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length
      (TranscriptAuthParts.absSlice raw) history
    rw [same, counted, allocated]
    exact extended
  | some handle =>
    obtain ⟨packet, binding, decoded, sameHandle, samePacket, entries, allocatedHandle⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAccept.accept_stamp
        configuration created credential selected pairs publicKey challenge candidate selectedAccept none raw handle
        client nextClient before after prior called
    have extended := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_some
      wire transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length
      (TranscriptAuthParts.absSlice raw) binding (sameHandle.trans allocatedHandle)
      (by simpa only [samePacket] using decoded) history
    rw [entries, counted, allocated]
    simpa only [allocatedHandle, Option.isSome_some, Bool.toNat_true] using extended

/-- An actual non-Accept callback keeps the SAME producer fields for an admitted local transcript extension. -/
theorem low_nonaccept_history_at (selectedAccept : Nat)
    (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (client : Lower) (before : LibState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × Lower) × LibState)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow low)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (history : History wire transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (next : PqxdhDeploymentInterface.Entry)
    (notParsed : RegistrationNativePlatformPublicAdapterTargetCoordinates.parses wire next = false)
    (noHandle : ∀ handle, RegistrationNativePlatformPublicAdapterTargetCoordinates.returns handle next = false)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none low).run client)).run before)) :
    History wire (transcript ++ [next]) result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  have quiet := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet
    configuration created credential selected pairs publicKey challenge candidate selectedAccept none
    low client before result allowed prior called
  rw [quiet.1, quiet.2.1, quiet.2.2]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept
    wire transcript before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length
    next notParsed noHandle history

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_accept_history_at includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts.query_facts, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAccept.accept_stamp, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_some]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_nonaccept_history_at includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_accept_history_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_accept_history_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_nonaccept_history_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_nonaccept_history_at
