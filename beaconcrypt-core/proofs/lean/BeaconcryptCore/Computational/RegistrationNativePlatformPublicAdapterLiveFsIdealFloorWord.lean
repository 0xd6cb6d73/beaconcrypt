-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative

/-! All four public Word query classes preserve the installed Server peer floor. Actual public views and disclosure queries retain their reached masked Native, while the original low dispatcher and optional KEM provider facts are supplied internally with every original reply and state outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH server_table)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}

private theorem mask_floor (before : Native n source P) (held : ServerFloorH before) :
    ServerFloorH (maskNative before) := by
  apply (server_table _).mpr
  exact (server_table before).mp held

/-- The actual public view retains the same installed Server table after its prescribed mask. -/
theorem view_floor (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle × State n source P KemSK)
    (reached : result ∈ support (Component.viewWord.run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.viewWord, Component.cellWork, viewQuery, StateT.run, simulateQ_pure,
    support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact mask_floor before.1.1 held

/-- Actual disclosure keeps every policy/cell outcome and the same masked installed Server table. -/
theorem read_floor (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × State n source P KemSK)
    (reached : result ∈ support ((Component.readWord created credential target transcript request).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [Component.readWord, Component.cellWork, readQuery, StateT.run, simulateQ_bind,
    simulateQ_pure, mem_support_bind_iff] at reached
  obtain ⟨reply, _, reached⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact mask_floor before.1.1 held

variable [primitive : AdapterSealPrimitive.Operations]

/-- Every literal public Word query supplies its concrete floor internally without a caller restriction. -/
theorem word_floor (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.wordQueries cfg rootIndex target query).run before)) : ServerFloorH result.2.1.1 := by
  cases query with
  | view => exact view_floor before held result reached
  | low parsed query =>
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.low_floor cfg rootIndex parsed query before held result reached
  | read transcript request => exact read_floor cfg.created cfg.credential target transcript request before held result reached
  | kem handle =>
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.read_kem cfg.setup cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge handle before held result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.view_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.view_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.view_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.read_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.read_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.read_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.word_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.word_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.word_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.low_floor]
