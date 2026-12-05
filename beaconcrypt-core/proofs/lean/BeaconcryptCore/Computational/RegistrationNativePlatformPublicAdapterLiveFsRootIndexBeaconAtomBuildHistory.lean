-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildLedgerSource
/-! Permanent successful Build receipts survive later handle consumption and identify the exact source producer of the first public response. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)

def BuiltFrom (entries : List Entry) (handle : Nat) (response : PqxdhServerRegistrationPublication.Response) : Prop :=
  ∃ entry ∈ entries, entry.binding.handle = handle ∧
    RegistrationNativeResponseCiphertext.EncodedFrom RegistrationNativePlatformConcreteSource.wire.encodeResponse
      entry.binding.accepted.pending.kem_ciphertext response.serialized

def BuildHistory (transcript : List PqxdhDeploymentInterface.Entry) (entries : List Entry) : Prop :=
  ∀ handle response, PqxdhDeploymentTranscript.buildOf transcript handle = some response → BuiltFrom entries handle response

theorem builtFrom_keep (before after : List Entry) (handle : Nat) (response : PqxdhServerRegistrationPublication.Response)
    (kept : ∀ entry, entry ∈ before → entry ∈ after) (prior : BuiltFrom before handle response) :
    BuiltFrom after handle response := by
  obtain ⟨entry, present, sameHandle, encoded⟩ := prior
  exact ⟨entry, kept entry present, sameHandle, encoded⟩

theorem buildHistory_empty : BuildHistory [] [] := by
  intro handle response found
  simp [PqxdhDeploymentTranscript.buildOf] at found

theorem buildHistory_append (transcript : List PqxdhDeploymentInterface.Entry)
    (before after : List Entry) (next : PqxdhDeploymentInterface.Entry)
    (prior : BuildHistory transcript before) (kept : ∀ entry, entry ∈ before → entry ∈ after)
    (fresh : ∀ handle response, PqxdhDeploymentTranscript.buildOf [next] handle = some response → BuiltFrom after handle response) :
    BuildHistory (transcript ++ [next]) after := by
  intro handle response found
  have joined : PqxdhDeploymentTranscript.buildOf (transcript ++ [next]) handle =
      (PqxdhDeploymentTranscript.buildOf transcript handle).or (PqxdhDeploymentTranscript.buildOf [next] handle) := by
    simp only [PqxdhDeploymentTranscript.buildOf, List.findSome?_append]
  rw [joined] at found
  cases earlier : PqxdhDeploymentTranscript.buildOf transcript handle with
  | none =>
    simp only [earlier, Option.or] at found
    exact fresh handle response found
  | some previous =>
    simp only [earlier, Option.or, Option.some.injEq] at found
    subst previous
    exact builtFrom_keep before after handle response kept (prior handle response earlier)

#guard_full_output_values buildHistory_append includes [builtFrom_keep]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.BuiltFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.BuiltFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.BuildHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.BuildHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.builtFrom_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.builtFrom_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.buildHistory_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.buildHistory_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.buildHistory_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.buildHistory_append
