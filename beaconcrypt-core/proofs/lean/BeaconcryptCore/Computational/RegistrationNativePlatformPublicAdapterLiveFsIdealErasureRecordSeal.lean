-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordJoin
/-! The actual ordinary record seal retains its original successful-only conversion of one hash bill from the effect counter to the native counter. Its same optional record and complete reached state are transported together, reusing the existing literal sealing call and original accounting. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal original successful raw-seal hash conversion keeps all other original bill and stored-state coordinates. -/
def recordRawSealViewedState (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let primitive := before.1.1.1.world.world.primitive
  let after := ((fun key cache =>
    let counts := primitive.1 key cache
    {counts with
      native := Function.update counts.native RawCtxMixedOwner.CallKind.hash (counts.native .hash + 1)
      effects := Function.update counts.effects PqxdhRecordLiftInterface.EffectKind.hash (counts.effects .hash - 1)}), primitive.2)
  ((replaceViewedPrimitive (source := source) after before.1.1, before.1.2), before.2)

/-- The SAME actual successful-only raw-seal charge commutes with the complete local state view. -/
theorem record_raw_seal_charge_view (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    slotView direction position (Records.ordinarySealCharge before) =
      recordRawSealViewedState (source := source) (slotView direction position before) := by
  rfl

/-- The same original raw sealing callback commits its hash conversion only after its actual successful optional record. -/
noncomputable def erasedRecordRawSeal (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) (Option CtxRomRecord) := fun before =>
  (fun result => (result.1, match result.1 with
    | none => result.2
    | some _ => recordRawSealViewedState (source := source) result.2)) <$>
      erasedRecordSealWord (source := source) decode material context plaintext before

/-- The actual raw seal jointly retains its original optional record and entire reached state, including None and the exact native/effect hash bill. -/
theorem record_raw_seal_view (direction : Direction) (position : Nat)
    (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (Records.rawSealWord decode material context plaintext).run before =
      (erasedRecordRawSeal (source := source) decode material context plaintext).run (slotView direction position before) := by
  have law := record_seal_word_view direction position decode material context plaintext before
  have mapped := congrArg (Functor.map (fun result => (result.1, match result.1 with
    | none => result.2
    | some _ => recordRawSealViewedState (source := source) result.2))) law
  have transport (reply : Option CtxRomRecord) (state : State n source P KemSK) :
      slotView direction position (match reply with
        | none => state
        | some _ => Records.ordinarySealCharge state) =
      (match reply with
        | none => slotView direction position state
        | some _ => recordRawSealViewedState (source := source) (slotView direction position state)) := by
    cases reply with
    | none => rfl
    | some _ => exact record_raw_seal_charge_view direction position state
  simp only [Records.rawSealWord, erasedRecordRawSeal, StateT.run, Functor.map_map,
    Prod.map, id_eq] at mapped ⊢
  convert mapped using 1
  congr 1
  funext result
  exact Prod.ext rfl (transport result.1 result.2)

/-- The actual raw-seal callback retains only its original literal CTX queries; its success charge adds no query. -/
theorem erased_record_raw_seal_queries (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    ((erasedRecordRawSeal (source := source) decode material context plaintext).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simp only [erasedRecordRawSeal, StateT.run, erasedRecordSealWord, bind_pure_comp]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
  apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
  exact material_sealing_queries decode material context plaintext

/-- The SAME actual original raw seal supplies its retained-query condition internally on the full reached state. -/
theorem record_raw_seal_queries (direction : Direction) (position : Nat)
    (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) :
    ((Records.rawSealWord decode material context plaintext).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [record_raw_seal_view]
  exact erased_record_raw_seal_queries decode material context plaintext (slotView direction position before)

/-- The actual raw seal jointly retains its original optional record, full charged local state and original replay/counters under Fits alone. -/
theorem record_raw_seal_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.rawSealWord decode material context plaintext).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((erasedRecordRawSeal (source := source) decode material context plaintext).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop (Prod.map id (slotView direction position))
    _ _ (record_raw_seal_view direction position decode material context plaintext before)
    (record_raw_seal_queries direction position decode material context plaintext before) (next, replay)

/-- The SAME raw seal and real native/effect charge preserve the approved stamp and BOTH original counters jointly. -/
theorem record_raw_seal_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.rawSealWord decode material context plaintext).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((erasedRecordRawSeal (source := source) decode material context plaintext).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop
    (Prod.map id (slotView direction position)) _ _ (record_raw_seal_view direction position decode material context plaintext before)
    (record_raw_seal_queries direction position decode material context plaintext before) (next, replay)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawSealViewedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawSealViewedState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_charge_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_charge_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordRawSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordRawSeal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_raw_seal_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_raw_seal_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_charge_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_raw_seal_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_sealing_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
