-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalRecords
/-! Actual ongoing Server/Beacon source fees retain installed transcript AD, real routing, all phases and dynamic writer outcomes. Source request counts are derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK Reader Response P E Value : Type} {base : OracleSpec I}
private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S ProbComp A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before
/-- Every actual source record operation has at most one shared hash, and only sends can invoke the capacity writer. -/
def cost (byteCap : Nat) (sending : Bool) : Nat := 64 + if sending then byteCap else 0
/-- Actual native Server records derive their hash/writer sampler fees on all routes from their source programs. -/
theorem server_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (byteCap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound byteCap)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : PqxdhRecordLiftWorld.State n) (previous : P) :
    (((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous).IsTotalQueryBound
      (cost byteCap query.isLeft) := by
  cases found : before.server with
  | none => cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, found, StateT.run]; all_goals trivial
  | some current =>
    simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, found, StateT.run, bind_pure_comp, map_apply, IsTotalQueryBound, isQueryBound_map_iff]
    cases query with
    | inl sending =>
      have bill := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws
        setup codec reserve byteCap bounded
        (PqxdhDeploymentNative.logged (MldsaServerRouting.send PqxdhRefinement.absBytes
          (fun _ => current.sender) sending.1 sending.2 current.records)) 1 1
        (PqxdhDeploymentCompileBudget.logged_bound _ _ _ []
          (MldsaServerRouting.send_bound PqxdhRefinement.absBytes (fun _ => current.sender) sending.1 sending.2 current.records .hash))
        (PqxdhDeploymentCompileBudget.logged_bound _ _ _ []
          (MldsaServerRouting.send_bound PqxdhRefinement.absBytes (fun _ => current.sender) sending.1 sending.2 current.records .writer))
        before.primitive previous
      simpa only [MldsaServerRouting.handler, StateT.run, IsTotalQueryBound, cost,
        Sum.isLeft, ite_true, Nat.mul_one] using bill
    | inr raw =>
      have bill := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws
        setup codec reserve byteCap bounded
        (PqxdhDeploymentNative.logged (MldsaServerRouting.receive PqxdhRefinement.absBytes route codec.frameRead raw current.records)) 1 0
        (PqxdhDeploymentCompileBudget.logged_bound _ _ _ []
          (MldsaServerRouting.raw_bound PqxdhRefinement.absBytes route codec.frameRead raw current.records .hash))
        (PqxdhDeploymentCompileBudget.logged_bound _ _ _ []
          (MldsaServerRouting.raw_bound PqxdhRefinement.absBytes route codec.frameRead raw current.records .writer))
        before.primitive previous
      simpa only [MldsaServerRouting.handler, StateT.run, IsTotalQueryBound, cost,
        Sum.isLeft, Bool.false_eq_true, ite_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero] using bill
/-- Actual Beacon records retain every phase and derive the same one-hash/send-writer fee. -/
theorem beacon_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (byteCap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound byteCap)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : PqxdhRecordLiftWorld.State n) (previous : P) :
    (((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous).IsTotalQueryBound
      (cost byteCap query.isLeft) := by
  cases found : before.owners[owner]? with
  | none => simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, found, StateT.run]; trivial
  | some phase =>
    have bill := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws
      setup codec reserve byteCap bounded
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))
      (match query with | .inl _ => RawCtxMixedOwner.sendCost .hash | .inr _ => RawCtxMixedOwner.receiveCost .hash)
      (match query with | .inl _ => RawCtxMixedOwner.sendCost .writer | .inr _ => RawCtxMixedOwner.receiveCost .writer)
      (PqxdhDeploymentCompileBudget.logged_bound _ _ _ []
        (PqxdhRecordLiftBeacon.handler_bound codec.frameRead query ⟨phase, before.ownerRaw owner⟩ .hash))
      (PqxdhDeploymentCompileBudget.logged_bound _ _ _ []
        (PqxdhRecordLiftBeacon.handler_bound codec.frameRead query ⟨phase, before.ownerRaw owner⟩ .writer))
      before.primitive previous
    cases query <;> simpa only [RegistrationNativePlatformOrdinaryWorld.beaconStep, found, StateT.run,
      bind_pure_comp, map_apply, IsTotalQueryBound, isQueryBound_map_iff, cost,
      RawCtxMixedOwner.sendCost, RawCtxMixedOwner.receiveCost, Sum.isLeft, Bool.false_eq_true,
      ite_true, ite_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero] using bill
/-- The real Cbor-refusal gate only shortens the current World record execution. -/
theorem world_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (byteCap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound byteCap)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : PqxdhRecordLiftWorld.State n) (previous : P) :
    (((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run before).run previous).IsTotalQueryBound
      (cost byteCap (RegistrationNativePlatformPublicExternalRecords.IsSend query)) := by
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run]
  cases CborRecordWorldClient.refusal (.inr (.inr query)) (CborRecordWorldCursor.worldShell before) with
  | some reply => trivial
  | none => cases query with
    | inl selected =>
      have bill := server_draws setup codec reserve byteCap bounded route selected before previous
      cases selected <;> simpa only [RegistrationNativePlatformOrdinaryWorld.handler, StateT.run,
        RegistrationNativePlatformPublicExternalRecords.IsSend, Sum.isLeft] using bill
    | inr selected =>
      have bill := beacon_draws setup codec reserve byteCap bounded selected.1 selected.2 before previous
      rcases selected with ⟨owner, request⟩
      cases request <;> simpa only [RegistrationNativePlatformOrdinaryWorld.handler, StateT.run,
        RegistrationNativePlatformPublicExternalRecords.IsSend, Sum.isLeft] using bill
private theorem lift_draws {source : RegistrationNativeMldsa.Source}
    (work : RegistrationNativePlatformOrdinaryWorld.M n P Value) (cap : Nat)
    (bounded : ∀ world previous, ((work.run world).run previous).IsTotalQueryBound cap)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (((RegistrationNativePlatformOrdinaryKemHandler.world work).run before).run previous).IsTotalQueryBound cap := by
  simpa only [RegistrationNativePlatformOrdinaryKemHandler.world, StateT.run, map_apply,
    IsTotalQueryBound, isQueryBound_map_iff] using bounded before.server.world.world.1 previous
/-- The literal native record service inherits its internally derived source costs, including owner-handle lookup and masking. -/
theorem record_draws {source : RegistrationNativeMldsa.Source}
    (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (byteCap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound byteCap)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (((RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserve route query).run before).run previous).IsTotalQueryBound
      (cost byteCap (RegistrationNativePlatformPublicExternalRecords.IsSend query)) := by
  cases query with
  | inl selected =>
    simpa only [RegistrationNativePlatformOrdinaryKemHandler.record] using
      lift_draws _ _ (world_draws setup (RegistrationNativeWire.ledgerCodec wire) reserve byteCap bounded route (.inl selected)) before previous
  | inr selected =>
    rcases selected with ⟨owner, request⟩
    cases found : before.beacons[owner]? with
    | none => cases request <;> simp only [RegistrationNativePlatformOrdinaryKemHandler.record, found, StateT.run]; all_goals trivial
    | some selected =>
      have bill := lift_draws _ _
        (world_draws setup (RegistrationNativeWire.ledgerCodec wire) reserve byteCap bounded route (.inr (selected.worldOwner, request))) before previous
      cases request <;> simpa only [RegistrationNativePlatformOrdinaryKemHandler.record, found, StateT.run,
        RegistrationNativePlatformPublicExternalRecords.IsSend] using bill
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.cost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.server_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.server_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.beacon_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.beacon_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.world_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.world_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.record_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.record_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.server_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws,
  BeaconcryptCore.Computational.MldsaServerRouting.send_bound,
  BeaconcryptCore.Computational.MldsaServerRouting.raw_bound,
  BeaconcryptCore.Computational.PqxdhDeploymentCompileBudget.logged_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.beacon_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws,
  BeaconcryptCore.Computational.PqxdhRecordLiftBeacon.handler_bound,
  BeaconcryptCore.Computational.PqxdhDeploymentCompileBudget.logged_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.world_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.server_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.beacon_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.record_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.lift_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.world_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler.record includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler.world,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.guarded]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.guarded includes [
  BeaconcryptCore.Computational.CborRecordWorldClient.refusal,
  BeaconcryptCore.Computational.CborRecordWorldCursor.worldShell,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.handler]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.serverStep includes [
  BeaconcryptCore.Computational.MldsaServerRouting.handler,
  BeaconcryptCore.Computational.PqxdhDeploymentNative.logged,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.primitives]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.beaconStep includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftBeacon.handler,
  BeaconcryptCore.Computational.PqxdhDeploymentNative.logged,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.primitives]
