-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
/-! The actual public ledger Build records precisely the reply of its literal Get-derived client Low callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)

variable {Reader Response : Type}

/-- The actual original public Build is exactly one Low Build and its literal successful-or-refused query/reply ledger append. -/
theorem original_build_source (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : Nat) (application : Option (Slice U8)) (before : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P
      (.inl (.inr (.build handle application)))).run before =
      (fun reply => (reply, RegistrationNativeLedger.record before ⟨.inl (.inr (.build handle (application.map TranscriptAuthParts.absSlice))), reply⟩)) <$>
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build handle application)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source]
  simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedger.query_forward,
    simulateQ_map, simulateQ_spec_query, RegistrationNativeInterface.project]
  have literal : RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build handle (application.map TranscriptAuthParts.absSlice))) =
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build handle application)) := by
    simpa only [RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr (.build handle application))
  simp only [literal, Functor.map_map, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.project]

/-- Append the literal public Build bytes and actual reply to the complete native ledger. -/
private def recordBuild (handle : Nat) (application : Option (Slice U8)) (reply : Option PqxdhServerRegistrationPublication.Response) (before : RegistrationNativeLedger.State) : RegistrationNativeLedger.State :=
  RegistrationNativeLedger.record before ⟨.inl (.inr (.build handle (application.map TranscriptAuthParts.absSlice))), reply⟩

/-- Both native and original public transcripts append the literal Build bytes and actual reply. -/
private theorem record_build_transcripts (handle : Nat) (application : Option (Slice U8)) (reply : Option PqxdhServerRegistrationPublication.Response) (before : RegistrationNativeLedger.State) :
    (recordBuild handle application reply before).transcript = before.transcript ++ [⟨.inl (.inr (.build handle (application.map TranscriptAuthParts.absSlice))), reply⟩] ∧
      (recordBuild handle application reply before).ledger.transcript = before.ledger.transcript ++ [⟨.inl (.inr (.build handle (application.map TranscriptAuthParts.absSlice))), reply⟩] :=
  ⟨rfl, rfl⟩

/-- The original lowered ledger runs one actual Build callback and appends exactly its raw query and reply, retaining the same reached client state. -/
theorem build_source (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : Nat) (application : Option (Slice U8)) (before : ClientState n source KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
      (.inl (.inl (.inr (.build handle application))))).run before =
      (fun actual : Option PqxdhServerRegistrationPublication.Response × ClientState n source KemSK =>
        (actual.1, { actual.2 with ledger := RegistrationNativeLedger.record before.ledger ⟨.inl (.inr (.build handle (application.map TranscriptAuthParts.absSlice))), actual.1⟩ })) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl (.inr (.build handle application)))).run before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp]
  have original := original_build_source crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds handle application before.ledger
  change _ = (fun reply : Option PqxdhServerRegistrationPublication.Response => (reply, recordBuild handle application reply before.ledger)) <$>
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build handle application)) at original
  have lifted := congrArg (fun work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option PqxdhServerRegistrationPublication.Response × RegistrationNativeLedger.State) =>
    (fun actual : (Option PqxdhServerRegistrationPublication.Response × RegistrationNativeLedger.State) × ClientState n source KemSK =>
      (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none) work).run before) original
  simp only [simulateQ_map, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query, Functor.map_map] at lifted
  convert lifted using 1 <;> rfl

#guard_full_output_values original_build_source includes [
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source,
  RegistrationNativePlatformPublicAdapterLedgerCompile.original]
#guard_full_output_values build_source includes [original_build_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.original_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.original_build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.build_source
