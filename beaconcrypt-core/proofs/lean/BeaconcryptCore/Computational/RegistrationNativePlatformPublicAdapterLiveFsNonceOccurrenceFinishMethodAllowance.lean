-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishPreparationAllowance

/-! The actual observed Finish commits its returned locals over the same reached Native state and keeps the full reply, observations and Word. Its local directional physical allowance survives that exact rejoin and whole-result compilation, jointly with zero selected seals. Total selected-root birth uniqueness remains an internal lifetime obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhRecordLiftInterface PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The literal fresh reached-state rejoin changes local/administrative fields without replacing either physical table. -/
theorem finish_rejoin_physical_frame (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : State n source P KemSK) :
    physicalTables (Component.BeaconFinish.rejoin owners environment before) = physicalTables before := rfl

/-- Actual observed Finish derives its physical role allowance internally at every entering observation list and full Word. -/
theorem finish_observed_role_allowance (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + beaconDirectionCredit direction := by
  rw [Component.BeaconFinish.observed_run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  have paid := finish_body_role_allowance direction ordinal setup selected pairs publicKey challenge exposed rootIndex index packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) actual entered
  have committed := finish_rejoin_physical_frame actual.1.1.2 actual.1.2 actual.2.2
  have same := record_allowance_frame direction ordinal actual.2.2.1.1.server.world.world
    (Component.BeaconFinish.rejoin actual.1.1.2 actual.1.2 actual.2.2).1.1.server.world.world
    (congrArg Prod.fst committed) (congrArg Prod.snd committed)
  have entering : recordAllowance direction ordinal (maskNative before.2.1.1).server.world.world =
      recordAllowance direction ordinal before.2.1.1.server.world.world := rfl
  rw [entering] at paid
  exact same.le.trans paid

/-- The complete public Finish returns its SAME reply/observations and reached Word under that local role allowance. -/
theorem finish_role_allowance (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + beaconDirectionCredit direction := by
  rw [Component.BeaconFinish.finish_run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact finish_observed_role_allowance direction ordinal setup selected pairs publicKey challenge exposed rootIndex index packet
    ([], before) actual entered

/-- Compilation preserves the entire actual observed result while transporting only its physical allowance inequality. -/
theorem compiled_finish_observed_role_allowance (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + beaconDirectionCredit direction :=
  finish_observed_role_allowance direction ordinal setup selected pairs publicKey challenge exposed rootIndex index packet
    before result.1 (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- The full compiled method keeps its actual observations, full Word and counter, with no supplied poststate or frame certificate. -/
theorem compiled_finish_role_allowance (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (counter : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + beaconDirectionCredit direction :=
  finish_role_allowance direction ordinal setup selected pairs publicKey challenge exposed rootIndex index packet
    before result.1 (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- The SAME actual compiled method jointly has zero selected seals and its internally derived local physical role allowance. -/
theorem compiled_finish_role_payment (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (counter : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter)) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 ∧
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
        recordAllowance direction ordinal before.1.1.server.world.world + beaconDirectionCredit direction :=
  ⟨compiled_finish_selected_seal_zero kdf world stop direction ordinal setup selected pairs publicKey challenge exposed
      rootIndex index packet before counter,
    compiled_finish_role_allowance kdf world stop direction ordinal setup selected pairs publicKey challenge exposed
      rootIndex index packet before counter result supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejoin_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejoin_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_role_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_role_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_role_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_role_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_role_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_role_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_role_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_role_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_role_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_role_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejoin_physical_frame excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_role_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_role_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_role_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_role_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_role_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_role_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_role_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_role_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_selected_seal_zero]
