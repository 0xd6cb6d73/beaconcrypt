-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordBase
/-! Physical table provenance is composed through the SAME actual record computation and its complete result. Intermediate bind facts are discharged by literal query laws; no independently supported execution or final caller certificate is introduced. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Algebraic bind transport keeps the SAME whole result. Its local head and continuation conditions are discharged internally for the original record callbacks. -/
theorem record_tag_bind {I A B T : Type} {spec : OracleSpec I}
    (work : OracleComp spec A) (follow : A → OracleComp spec B)
    (headTag : A → T) (tailTag : B → T) (fixed : T)
    (head : (fun actual => (headTag actual, actual)) <$> work =
      (fun actual => (fixed, actual)) <$> work)
    (tail : ∀ actual, (fun result => (tailTag result, result)) <$> follow actual =
      (fun result => (headTag actual, result)) <$> follow actual) :
    (fun result => (tailTag result, result)) <$> (work >>= follow) =
    (fun result => (fixed, result)) <$> (work >>= follow) := by
  rw [map_bind, map_bind]
  calc
    _ = work >>= (fun actual => (fun result => (headTag actual, result)) <$> follow actual) :=
      congrArg (fun continuation => work >>= continuation) (funext tail)
    _ = ((fun actual => (headTag actual, actual)) <$> work) >>=
        (fun tagged => (fun result => (tagged.1, result)) <$> follow tagged.2) := by
      rw [bind_map_left]
    _ = ((fun actual => (fixed, actual)) <$> work) >>=
        (fun tagged => (fun result => (tagged.1, result)) <$> follow tagged.2) :=
      congrArg (fun taggedWork => taggedWork >>=
        (fun tagged => (fun result => (tagged.1, result)) <$> follow tagged.2)) head
    _ = _ := by rw [bind_map_left]

/-- Arbitrary original platform work retains the actual physical table jointly with its actual returned reply and P state, without a success or platform-equality premise. -/
theorem record_platform_work_physical_owners_tag {A : Type} (work : StateT P ProbComp A)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (erasedPlatformWork work).run before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (erasedPlatformWork work).run before := by
  simp only [erasedPlatformWork, StateT.run, Functor.map_map]
  exact congrArg (fun update => update <$> simulateQ ctxQueries
    (simulateQ Known.coin (work.run (viewedPlatform before))))
    (funext fun result => congrArg (fun owners =>
      (owners, (result.1, replaceViewedPlatform result.2 before)))
      (record_platform_physical_owners result.2 before))

/-- The actual optional record sealing call keeps its original None/Some reply and full reached state while retaining the entering physical table. -/
theorem record_seal_word_physical_owners_tag (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      erasedRecordSealWord decode material context plaintext before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      erasedRecordSealWord decode material context plaintext before := by
  simp only [erasedRecordSealWord, bind_pure_comp, Functor.map_map]
  congr 1
  funext reply
  cases reply with
  | none => rfl
  | some record =>
    change (recordPhysicalOwners (afterViewedRecordSeal material context record before),
      (some record, afterViewedRecordSeal material context record before)) =
      (recordPhysicalOwners before, (some record, afterViewedRecordSeal material context record before))
    rw [record_after_seal_physical_owners]

/-- Successful-only raw hash-bill conversion retains the SAME actual seal reply and reached state while preserving its physical table. -/
theorem record_raw_seal_physical_owners_tag (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (erasedRecordRawSeal decode material context plaintext).run before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (erasedRecordRawSeal decode material context plaintext).run before := by
  have joined := record_tag_bind (erasedRecordSealWord decode material context plaintext before)
    (fun head => pure (head.1, match head.1 with
      | none => head.2
      | some _ => recordRawSealViewedState (source := source) head.2))
    (fun head => recordPhysicalOwners head.2) (fun result => recordPhysicalOwners result.2)
    (recordPhysicalOwners before) (record_seal_word_physical_owners_tag decode material context plaintext before)
    (by intro head; rcases head with ⟨reply, reached⟩; cases reply <;> rfl)
  simp only [erasedRecordRawSeal, StateT.run, bind_pure_comp] at joined ⊢
  convert joined using 1

/-- The actual writer retains every attempted frame and returned P state jointly while preserving the entering physical table, without assuming allocation or write success. -/
theorem record_writer_physical_owners_tag
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordWriter reserve frame).run past).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordWriter reserve frame).run past).run before) := by
  have joined := record_tag_bind
    ((erasedPlatformWork (RegistrationNativePlatformOrdinaryWriter.write reserve frame)).run before)
    (fun head => pure ((head.1, past ++ [frame]), recordNativeViewedCharge .writer head.2))
    (fun head => recordPhysicalOwners head.2) (fun result => recordPhysicalOwners result.2)
    (recordPhysicalOwners before)
    (record_platform_work_physical_owners_tag (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before)
    (by intro head; rcases head with ⟨reply, reached⟩; rfl)
  simpa only [erasedRecordWriter, StateT.run, bind_pure_comp] using joined

/-- Original AD admission, raw sealing and SAME reached-state writer continuation preserve the entering table jointly with every reply, attempted frame and charged state. -/
theorem record_sealing_physical_owners_tag (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordSealing decode reserve input).run past).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordSealing decode reserve input).run past).run before) := by
  dsimp only [erasedRecordSealing, StateT.run]
  split
  · rename_i admitted
    apply record_tag_bind _ _ (fun head => recordPhysicalOwners head.2) _ _
    · exact record_raw_seal_physical_owners_tag decode input.material
        (Records.rawSealContext input.sequence input.context admitted) input.context.plaintext before
    · intro head
      rcases head with ⟨reply, reached⟩
      cases reply with
      | none => rfl
      | some record =>
        exact record_writer_physical_owners_tag reserve
          ⟨input.sequence, input.context.senderId, record.encode⟩ past reached
  · rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_work_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_work_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_physical_owners_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind includes [
  bind_map_left]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_work_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_physical_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPlatformWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_after_seal_physical_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSealWord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_word_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_work_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_bind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_physical_owners_tag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
