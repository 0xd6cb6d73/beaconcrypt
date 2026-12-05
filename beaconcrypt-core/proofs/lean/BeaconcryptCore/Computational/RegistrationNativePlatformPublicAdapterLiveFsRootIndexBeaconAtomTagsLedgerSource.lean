-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
/-! The actual public ledger Finish publishes precisely the raw input and reply of its single Low Finish callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)

variable {Reader Response : Type}

/-- The actual original public Finish is exactly one Low Finish and its literal successful-or-refused query/reply ledger append. -/
theorem original_finish_source (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (index : Nat) (raw : Slice U8) (before : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P
      (.inl (.inr (.finish index raw)))).run before =
      (fun reply => (reply, RegistrationNativeLedger.record before ⟨.inl (.inr (.finish index (TranscriptAuthParts.absSlice raw))), reply⟩)) <$>
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.finish index raw)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerFrame.original_source]
  simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedger.query_forward,
    simulateQ_map, simulateQ_spec_query, RegistrationNativeInterface.project]
  have literal : RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.finish index (TranscriptAuthParts.absSlice raw))) =
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.finish index raw)) := by
    simpa only [RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr (.finish index raw))
  simp only [literal, Functor.map_map, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.project]

/-- First-success lookup distributes over a literal transcript append. -/
theorem finish_lookup_append (transcript suffix : List PqxdhDeploymentInterface.Entry) (index : Nat) :
    PqxdhDeploymentTranscript.finishOf (transcript ++ suffix) index =
      (PqxdhDeploymentTranscript.finishOf transcript index).or (PqxdhDeploymentTranscript.finishOf suffix index) := by
  unfold PqxdhDeploymentTranscript.finishOf
  exact List.findSome?_append

/-- A published successful Finish is unchanged by any subsequent public append. -/
theorem finish_lookup_keep (transcript suffix : List PqxdhDeploymentInterface.Entry) (index : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.finishOf transcript index = some raw) :
    PqxdhDeploymentTranscript.finishOf (transcript ++ suffix) index = some raw := by
  rw [finish_lookup_append, found]
  rfl

/-- The literal Finish append supplies precisely its own raw bytes when no earlier success exists. -/
theorem finish_lookup_fresh (transcript : List PqxdhDeploymentInterface.Entry) (index : Nat) (raw application : Pqxdh.Bytes)
    (fresh : PqxdhDeploymentTranscript.finishOf transcript index = none) :
    PqxdhDeploymentTranscript.finishOf (transcript ++ [⟨.inl (.inr (.finish index raw)), some application⟩]) index = some raw := by
  rw [finish_lookup_append, fresh]
  simp [PqxdhDeploymentTranscript.finishOf, Option.or]

/-- A refused Finish does not create a first-success receipt. -/
theorem finish_lookup_refused (transcript : List PqxdhDeploymentInterface.Entry) (index target : Nat) (raw : Pqxdh.Bytes) :
    PqxdhDeploymentTranscript.finishOf (transcript ++ [⟨.inl (.inr (.finish target raw)), none⟩]) index =
      PqxdhDeploymentTranscript.finishOf transcript index := by
  have absent : PqxdhDeploymentTranscript.finishOf [⟨.inl (.inr (.finish target raw)), none⟩] index = none := rfl
  rw [finish_lookup_append, absent]
  cases PqxdhDeploymentTranscript.finishOf transcript index <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.original_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.original_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_append' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_keep' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_fresh' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_refused' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_lookup_refused
