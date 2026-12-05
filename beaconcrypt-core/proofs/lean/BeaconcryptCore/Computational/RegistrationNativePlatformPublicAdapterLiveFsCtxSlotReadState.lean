-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotReadQueries

/-! The actual read boundary carries its complete reached native, provider, permanent receipt list and root cache. Ordinary reads preserve the exact original state projection; a hidden skipped read changes the reply to stopped while retaining that same lower state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The original stateful read masks only current Native before applying policy and the actual disclosure branch. -/
noncomputable def readQuery {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    StateT (State n source P KemSK) (OracleComp (Spec + unifSpec))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) := fun before => do
  let current := maskNative before.1.1
  let reply ← readAfterPolicy created credential target transcript request current
  pure (reply, ((current, before.1.2), before.2))

/-- The unchanged lower read poststate retains provider, chronological receipts and root-cache ordinal. -/
def afterRead {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

/-- Every unwithheld actual read has the complete original reply and reached lower poststate. -/
theorem read_query_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State n source P KemSK)
    (unwithheld : withheld target transcript request (maskNative before.1.1) = false) :
    Prod.map id (projectState key cache) <$>
      simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        ((readQuery created credential target transcript request).run before) =
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target transcript
        request).run (projectState key cache before)) := by
  simp only [readQuery, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH, StateT.run,
    simulateQ_bind, simulateQ_pure, map_bind, map_pure, Prod.map_def, id_eq, projectState, projectWord]
  rw [← mask_native_source, ← read_unwithheld_source crypto world stop direction ordinal key cache
    created credential target transcript request (maskNative before.1.1) unwithheld]

/-- A hidden read retains the complete reached lower state on both sides while exposing the exact source key only on the original side. -/
theorem read_query_withheld {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State n source P KemSK)
    (stopped : withheld target transcript request (maskNative before.1.1) = true) :
    ∃ nonce : PqxdhFullSecretInputKdf.NonceOutput,
      simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        ((readQuery created credential target transcript request).run before) = pure (.stopped, afterRead before) ∧
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target transcript
          request).run (projectState key cache before)) =
        pure (materialReply (.Some (RawCtxSelectedMessageKey.interpret key (.hidden nonce))),
          projectState key cache (afterRead before)) := by
  obtain ⟨nonce, slotRead, originalRead⟩ := read_withheld_source (KemSK := KemSK)
    crypto world stop direction ordinal key cache created credential target transcript request
      (maskNative before.1.1) stopped
  refine ⟨nonce, ?_, ?_⟩
  · simp only [readQuery, StateT.run, simulateQ_bind, simulateQ_pure]
    rw [slotRead]
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH, StateT.run,
      simulateQ_bind, simulateQ_pure, projectState, projectWord]
    rw [← mask_native_source, originalRead]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_withheld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_withheld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_withheld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_withheld_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_native_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readQuery excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]
