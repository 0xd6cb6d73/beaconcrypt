-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureLow
/-! Concrete primitive-coordinate work retains every original owner, provider, saved-read and cache coordinate. Coin/hash command cases instantiate this actual lens internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native RecordState State)
open CtxRomAuth AdaptiveCtxReceive

/-- The exact stored primitive counter/cache carrier. -/
abbrev PrimitiveStateType (n : Nat) :=
  ViewType (fun before : RecordState n => before.primitive)

/-- Commit only the actual primitive coordinate of the retained server. -/
def replaceViewedPrimitive {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (after : PrimitiveStateType n) (before : NativeViewType n source P) : NativeViewType n source P :=
  replaceViewedServer (source := source)
    {before.1 with world := {before.1.world with world :=
      {before.1.world.world with primitive := after}}} before

/-- The concrete primitive update leaves the physical owner coordinates used by the mask intact. -/
theorem nativeView_primitive_update {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) (after : PrimitiveStateType n) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := {before.server.world.world with primitive := after}}}} =
      replaceViewedPrimitive (source := source) after (nativeView direction position before) := rfl

/-- Canonical primitive work runs the same original action at the retained primitive state. -/
noncomputable def erasedPrimitiveWork {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK A : Type}
    (work : StateT (PrimitiveStateType n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A := fun before =>
  (fun result => (result.1,
    ((replaceViewedPrimitive (source := source) result.2 before.1.1, before.1.2), before.2))) <$>
      work.run before.1.1.1.world.world.primitive

/-- The exact original primitive-only world lens has the same joint reply and entire projected state. -/
theorem primitive_work_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (direction : Direction) (position : Nat)
    (work : StateT (PrimitiveStateType n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork (fun current =>
          (fun result => (result.1, {current with primitive := result.2})) <$>
            work.run current.primitive)).run before =
      (erasedPrimitiveWork (source := source) work).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork,
    erasedPrimitiveWork, StateT.run, Functor.map_map]
  rfl

/-- Add the exact original uniform bill to the retained primitive state. -/
def addViewedUniform {n : Nat} (before : PrimitiveStateType n) (bill : Nat) : PrimitiveStateType n :=
  ((fun key cache => { before.1 key cache with uniform := (before.1 key cache).uniform + bill }), before.2)

/-- Charge the exact original effect kind while retaining the full cache and other counts. -/
def chargeViewedKind {n : Nat} (kind : PqxdhRecordLiftInterface.EffectKind)
    (before : PrimitiveStateType n) : PrimitiveStateType n :=
  ((fun key cache =>
    let counts := before.1 key cache
    { counts with effects := Function.update counts.effects kind (counts.effects kind + 1) }), before.2)

/-- The original counted sample, including both original coin interpretation layers and its actual bill. -/
noncomputable def sampledPrimitive {n : Nat} {A : Type} (work : ProbComp A) :
    StateT (PrimitiveStateType n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A := fun before => do
  let result ← simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ctxQueries
    (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin
      ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0))
  pure (result.1, addViewedUniform before result.2)

/-- Canonical original coin query with its real effect charge, bill and current-only mask. -/
noncomputable def erasedBeaconCoins {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    QueryImpl unifSpec (StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec)) := fun coin before =>
  Prod.map id (maskViewedSlot (source := source)) <$>
    (erasedPrimitiveWork (source := source) (fun current =>
      (sampledPrimitive (unifSpec.query coin : ProbComp _)).run (chargeViewedKind .coin current))).run before

/-- Every actual coin query preserves the same original reply and full projected reached state. -/
theorem beacon_coins_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) :
    (fun coin (before : State n source P KemSK) =>
      Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins coin).run before) =
    (fun coin (before : State n source P KemSK) =>
      (erasedBeaconCoins (source := source) coin).run (slotView direction position before)) := by
  funext coin before
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects,
    PqxdhRecordLiftInterface.effectKind,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.addUniform,
    erasedBeaconCoins, sampledPrimitive, addViewedUniform, chargeViewedKind,
    erasedPrimitiveWork, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- The exact public hash and counter/cache update at the retained primitive coordinate. -/
noncomputable def hashPrimitive {n : Nat} (bytes : Pqxdh.Bytes) :
    StateT (PrimitiveStateType n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) CtxDigest := fun before => do
  let digest ← simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ctxQueries
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash bytes)
  pure (digest, ((fun key cache =>
    let oldCache := RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict key before.2 cache
    let oldCounts := before.1 key oldCache
    { oldCounts with uniform := oldCounts.uniform +
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hashBill bytes oldCache }),
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.touch before.2 (fun _ => ((), bytes))))

/-- Canonical actual hash command, retaining both the real effect charge and actual hash update. -/
noncomputable def erasedHashWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (bytes : Pqxdh.Bytes) : StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) CtxDigest := fun before =>
  Prod.map id (maskViewedSlot (source := source)) <$>
    (erasedPrimitiveWork (source := source) (fun current =>
      (hashPrimitive bytes).run (chargeViewedKind .hash current))).run before

/-- The original hash command has the same original digest and complete projected reached state. -/
theorem hash_word_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (bytes : Pqxdh.Bytes)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries
          (.inr (.hash bytes))).run before =
      (erasedHashWord (source := source) bytes).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects,
    PqxdhRecordLiftInterface.effectKind,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterPublicHash,
    erasedHashWord, hashPrimitive, chargeViewedKind,
    erasedPrimitiveWork, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- The actual observation list paired with the complete projected slot state. -/
abbrev ObservedViewType (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
    SlotViewType n source P KemSK

/-- Lift the same canonical callback while retaining its incoming actual observation list. -/
noncomputable def erasedLiftObserved {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK A : Type}
    (work : StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A) :
    StateT (ObservedViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

/-- Observation lifting transports one and the same full callback computation. -/
theorem lifted_work_map {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (direction : Direction) (position : Nat)
    (work : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceM n source P KemSK A)
    (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.liftObserved work).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (Prod.map id (slotView direction position) <$> work.run before.2) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.liftObserved,
    StateT.run, Functor.map_map]
  rfl

/-- The actual typed coin command retains both its original observation list and full projected state. -/
theorem typed_coins_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat) :
    (fun coin (before : ObservedSlotState n source P KemSK) =>
      Prod.map id (observedSlotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries cfg rootIndex exposed
          (.inl coin)).run before) =
    (fun coin (before : ObservedSlotState n source P KemSK) =>
      (erasedLiftObserved (erasedBeaconCoins (source := source) coin)).run
        (observedSlotView direction position before)) := by
  funext coin before
  change Prod.map id (observedSlotView direction position) <$>
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.liftObserved
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins coin)).run before = _
  rw [lifted_work_map]
  rw [congrFun (congrFun (beacon_coins_view (n := n) (source := source) (P := P) (KemSK := KemSK)
    direction position) coin) before.2]
  rfl

/-- The actual typed hash command keeps the original digest, observation list and full projected state. -/
theorem typed_hash_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (bytes : Pqxdh.Bytes) (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries cfg rootIndex exposed
          (.inr (.hash bytes))).run before =
      (erasedLiftObserved (erasedHashWord (source := source) bytes)).run
        (observedSlotView direction position before) := by
  change Prod.map id (observedSlotView direction position) <$>
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.liftObserved
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries (.inr (.hash bytes)))).run before = _
  rw [lifted_work_map, hash_word_view]
  rfl

#guard_full_output_values sampledPrimitive includes [PqxdhRecordLiftWorld.countCoin, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ctxQueries]
#guard_full_output_values erasedBeaconCoins includes [sampledPrimitive, chargeViewedKind, maskViewedSlot]
#guard_full_output_values erasedHashWord includes [hashPrimitive, chargeViewedKind, maskViewedSlot]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PrimitiveStateType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PrimitiveStateType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPrimitive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_primitive_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_primitive_update
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPrimitiveWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPrimitiveWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.primitive_work_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.primitive_work_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.addViewedUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.addViewedUniform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeViewedKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeViewedKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sampledPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sampledPrimitive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBeaconCoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBeaconCoins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_coins_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beacon_coins_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hashPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hashPrimitive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedHashWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedHashWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hash_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hash_word_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ObservedViewType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ObservedViewType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLiftObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLiftObserved
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lifted_work_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lifted_work_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_view
