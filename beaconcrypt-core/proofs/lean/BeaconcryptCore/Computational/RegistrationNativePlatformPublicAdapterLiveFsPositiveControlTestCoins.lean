-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlLedgerTest
/-! The original Test coin keeps its real World charge, masked accounting and complete reached H state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- The actual coin boundary increments its coin-effect count and applies the original final uniform-accounting mask, retaining every other reached field. -/
noncomputable def coinAfterH (before : StateH n source P KemSK) : StateH n source P KemSK :=
  let native := before.1.1
  let current := { native with server := { native.server with world := { native.server.world with
    world := chargeKindH .coin native.server.world.world } } }
  ((maskNativeH current, before.1.2), before.2)

/-- The actual native coin is exactly the original uniform query with its complete charged and masked H poststate. -/
theorem beacon_coins_h_run (bound : Nat) (before : StateH n source P KemSK) :
    (beaconCoinsH bound).run before =
      (fun value : Fin (bound + 1) => (value, coinAfterH before)) <$>
        (CellSpec.query (.inr bound) : OracleComp CellSpec (Fin (bound + 1))) := by
  simp only [beaconCoinsH, finishNativeH, worldWorkH, nativeWorkH, StateT.run, effectsH,
    sampledH, PqxdhRecordLiftWorld.countCoin, simulateQ_spec_query, simulateQ_map,
    coins, Functor.map_map]
  simp only [bind_map_left]
  rfl

/-- The concrete reached coin poststate preserves all private protocol fields while retaining its actual accounting effects. -/
theorem coin_after_fields (before : StateH n source P KemSK) :
    (coinAfterH before).1.1.beacons = before.1.1.beacons ∧
    serverStoreH (coinAfterH before) = serverStoreH before ∧
    (coinAfterH before).1.1.server.world.world.owners = before.1.1.server.world.world.owners ∧
    (coinAfterH before).1.1.roots = before.1.1.roots ∧
    (coinAfterH before).1.1.parsedAccepts = before.1.1.parsedAccepts ∧
    (coinAfterH before).1.2 = before.1.2 ∧ (coinAfterH before).2 = before.2 ∧
    frontendImage (coinAfterH before) = frontendImage before := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual prior view mask is absorbed by this same final native mask, without removing the real coin effect charge. -/
theorem coin_after_mask (before : StateH n source P KemSK) :
    coinAfterH ((maskNativeH before.1.1, before.1.2), before.2) = coinAfterH before := rfl

/-- The SAME installed public sender and lineage remain present after the original coin's full reached-state update. -/
theorem coin_after_sender_at
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (depth : Nat)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit Unit) :
    SenderAt direction depth (coinAfterH before) ↔ SenderAt direction depth before := by
  cases direction <;> rfl

/-- A coin low callback ticks the real disclosure position but leaves roots, snapshots, disclosures, stop flag and the still-open outer ledger intact. -/
theorem coin_client_after (bound : Nat) (value : Fin (bound + 1))
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (before : StateH n source P KemSK)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope (.inl (.inl bound)) value []
      (viewH (maskNativeH before.1.1)) client =
      ⟨client.ledger, client.roots, client.snapshots,
        RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history, client.flag⟩ := by
  cases scope <;> rfl

section RuntimeCoin
variable [AdapterSealPrimitive.Operations]

/-- The public low coin maps only its actual reply and local root observations over the full reached native coin callback. -/
theorem public_coin_h_run (cfg : Runtime n source P KemSK E base) (rootIndex parsed bound : Nat)
    (before : StateH n source P KemSK) :
    (lowH cfg rootIndex parsed (.inl (.inl bound))).run before =
      (fun actual => ((actual.1, []), actual.2)) <$> (beaconCoinsH bound).run before := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter]
  change (runObservedH (simulateQ (typedH cfg rootIndex _)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inl bound))))).run before = _
  rw [simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
  change (runObservedH (simulateQ (typedH cfg rootIndex _)
    (RegistrationNativeRawAdapter.TypedSpec.query (.inl bound) :
      OracleComp RegistrationNativeRawAdapter.TypedSpec (Fin (bound + 1))))).run before = _
  rw [simulateQ_spec_query]
  exact runObservedH_lift _ _

/-- Interpreting this actual coin under ANY chosen World/stop uses the original uniform coin distribution and the SAME complete reached H poststate. -/
theorem public_coin_sampled_run (cfg : Runtime n source P KemSK E base)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex parsed bound : Nat) (before : StateH n source P KemSK) :
    simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((lowH cfg rootIndex parsed (.inl (.inl bound))).run before) =
      (fun value : Fin (bound + 1) => ((value, []), coinAfterH before)) <$>
        (unifSpec.query bound : ProbComp (Fin (bound + 1))) := by
  rw [public_coin_h_run, beacon_coins_h_run, Functor.map_map]
  simp only [simulateQ_map, simulateQ_spec_query]
  rfl

/-- Every original finite coin reply has support together with its actual charged and masked full H poststate. -/
theorem public_coin_supported (cfg : Runtime n source P KemSK E base)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex parsed bound : Nat) (before : StateH n source P KemSK) (value : Fin (bound + 1)) :
    ((value, []), coinAfterH before) ∈ support
      (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((lowH cfg rootIndex parsed (.inl (.inl bound))).run before)) := by
  rw [public_coin_sampled_run, support_map]
  exact ⟨value, mem_support_query _ _, rfl⟩

/-- The original low/view client supports every actual coin reply at the SAME full client/H poststate, with its real history tick and no fabricated snapshot. -/
theorem client_coin_h_supported (cfg : Runtime n source P KemSK E base)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (bound : Nat) (value : Fin (bound + 1))
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK) :
    (value, (⟨client.ledger, client.roots, client.snapshots,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history, client.flag⟩, coinAfterH before)) ∈
      support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
            RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
          (wordH cfg rootIndex target) (.inl (.inl bound))).run (client, before))) := by
  have actual := public_coin_supported cfg world stop rootIndex
    (maskNativeH before.1.1).parsedAccepts bound ((maskNativeH before.1.1, before.1.2), before.2) value
  rw [coin_after_mask] at actual
  have lifted := client_low_h_supported cfg (CellService.impl cfg.setup.source world stop + CellService.coins)
    rootIndex target scope (.inl (.inl bound)) client before ((value, []), coinAfterH before) actual
  simpa only [coin_client_after] using lifted

end RuntimeCoin

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coinAfterH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coinAfterH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_coins_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_coins_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_after_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_after_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_after_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_after_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_after_sender_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_after_sender_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_client_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coin_client_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_coin_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_coin_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_coin_sampled_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_coin_sampled_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_coin_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_coin_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_coin_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_coin_h_supported
