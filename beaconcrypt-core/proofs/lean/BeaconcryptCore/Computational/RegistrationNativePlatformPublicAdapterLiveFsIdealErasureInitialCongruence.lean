-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialPrepare
/-! The real fallible prefix uses one original allocation and the exact selected-whole or known-raw input view. The complete continuation is transported from the same joint computation, never from independently paired supports. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Kernel : Type}

/-- The selected-or-known view inherits Fits, retaining known bytes literally. -/
theorem material_plaintext_fits {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot) : Fits (materialPlaintextView keep material) direction position := by
  intro left right same
  cases material with
  | hidden nonce => exact fits left right (Sum.inr.inj same)
  | known value =>
    have bytes : left = right := Sum.inl.inj same
    subst right
    exact ⟨rfl, fun _ => rfl⟩

/-- A common mapped joint computation transports compatible continuations; no support inverse is used. -/
theorem bind_joint_view_congr {ι A B R : Type} {spec : OracleSpec ι}
    (view : A → B) (base : A) (left right : OracleComp spec A)
    (same : view <$> left = view <$> right) (leftNext rightNext : A → OracleComp spec R)
    (compatible : ∀ a b, view a = view b → leftNext a = rightNext b) :
    left >>= leftNext = right >>= rightNext := by
  classical
  let pick : B → A := fun b => if found : ∃ a, view a = b then Classical.choose found else base
  have picked (a : A) : view (pick (view a)) = view a := by
    simp only [pick, dite_eq_left (show ∃ x, view x = view a from ⟨a, rfl⟩)]
    exact Classical.choose_spec (show ∃ x, view x = view a from ⟨a, rfl⟩)
  calc
    left >>= leftNext = (view <$> left) >>= (fun b => rightNext (pick b)) := by
      simp only [bind_map_left]
      apply bind_congr
      intro a
      exact compatible a (pick (view a)) (picked a).symm
    _ = (view <$> right) >>= (fun b => rightNext (pick b)) := by rw [same]
    _ = right >>= rightNext := by
      simp only [bind_map_left]
      apply bind_congr
      intro a
      exact (compatible a (pick (view a)) (picked a).symm).symm.trans (compatible a a rfl)

/-- The actual platform join retains the same whole-input view and complete reached projected state jointly. -/
theorem platform_join_kept_congr {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (leftFirst leftSecond rightFirst rightSecond : Slice U8)
    (same : joinedWhole keep leftFirst leftSecond = joinedWhole keep rightFirst rightSecond)
    (before : SlotViewType n source P KemSK) :
    Prod.map (joinedResultView keep) id <$> (erasedPlatformWork (source := source)
      ((AdapterSealJoinBytes.join allocation leftFirst leftSecond).run)).run before =
    Prod.map (joinedResultView keep) id <$> (erasedPlatformWork (source := source)
      ((AdapterSealJoinBytes.join allocation rightFirst rightSecond).run)).run before := by
  have joint := join_kept_run_congr keep fits allocation leftFirst leftSecond rightFirst rightSecond same
    (viewedPlatform (source := source) before)
  have lifted := congrArg (fun work => simulateQ ctxQueries (simulateQ Known.coin work)) joint
  simp only [simulateQ_map] at lifted
  have mapped := congrArg (Functor.map (fun result =>
    (result.1, replaceViewedPlatform (source := source) result.2 before))) lifted
  simpa only [StateT.run, erasedPlatformWork, Functor.map_map, Prod.map, id_eq] using mapped

/-- Actual refusal retains the same original candidate control from the W1 coordinates. -/
theorem initial_previous_of_fields {K : Type} (keep : Pqxdh.Bytes → K)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) :
    left.state.candidate.previous_state = right.state.candidate.previous_state := by
  have candidate := congrArg (fun viewed => viewed.1.1) fields
  exact congrArg (fun value => value.previous_state) candidate

/-- The real post-allocation continuation depends only on the same joint selected-whole or known-raw input view. -/
theorem prepare_reply_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (allocatedLeft allocatedRight : RustM (Option (alloc.vec.Vec U8)) × SlotViewType n source P KemSK)
    (same : Prod.map (joinedResultView (materialPlaintextView keep left.material)) id allocatedLeft =
      Prod.map (joinedResultView (materialPlaintextView keep right.material)) id allocatedRight) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedPrepareReply (source := source) decode writer left allocatedLeft)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedPrepareReply (source := source) decode writer right allocatedRight)) := by
  rcases allocatedLeft with ⟨leftReply, leftState⟩
  rcases allocatedRight with ⟨rightReply, rightState⟩
  have states : leftState = rightState := congrArg Prod.snd same
  subst rightState
  have replies := congrArg Prod.fst same
  simp only [Prod.map] at replies
  have previous := initial_previous_of_fields keep left right fields
  cases leftReply with
  | fail error =>
    cases rightReply with
    | fail other =>
      have equal : error = other := RustM.fail.inj replies
      subst other
      rfl
    | div => cases replies
    | ok value => cases value <;> cases replies
  | div =>
    cases rightReply with
    | fail error => cases replies
    | div => rfl
    | ok value => cases value <;> cases replies
  | ok leftValue =>
    cases leftValue with
    | none =>
      cases rightReply with
      | fail error => cases replies
      | div => cases replies
      | ok rightValue =>
        cases rightValue with
        | none => simp only [erasedPrepareReply, previous]
        | some bytes => cases replies
    | some leftBytes =>
      cases rightReply with
      | fail error => cases replies
      | div => cases replies
      | ok rightValue =>
        cases rightValue with
        | none => cases replies
        | some rightBytes =>
          exact initial_sealing_erased_congr keep kdf world stop direction position fits decode writer
            left right fields leftBytes rightBytes (Option.some.inj (RustM.ok.inj replies)) leftState

/-- The actual ordered prefix join composes with the original continuation over its SAME reached state. -/
theorem prefixed_prepare_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (leftFirst leftSecond rightFirst rightSecond : Slice U8)
    (whole : joinedWhole (materialPlaintextView keep left.material) leftFirst leftSecond =
      joinedWhole (materialPlaintextView keep right.material) rightFirst rightSecond)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (do let allocated ← (erasedPlatformWork (source := source)
            ((AdapterSealJoinBytes.join allocation leftFirst leftSecond).run)).run before
          erasedPrepareReply (source := source) decode writer left allocated)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (do let allocated ← (erasedPlatformWork (source := source)
            ((AdapterSealJoinBytes.join allocation rightFirst rightSecond).run)).run before
          erasedPrepareReply (source := source) decode writer right allocated)) := by
  have material : left.material = right.material := congrArg Prod.fst
    (initial_seal_coordinates (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left right fields)
  have common : joinedWhole (materialPlaintextView keep left.material) leftFirst leftSecond =
      joinedWhole (materialPlaintextView keep left.material) rightFirst rightSecond := by
    simpa only [material] using whole
  have joint := platform_join_kept_congr (materialPlaintextView keep left.material)
    (material_plaintext_fits keep fits left.material) allocation leftFirst leftSecond rightFirst rightSecond common before
  have interpreted := congrArg (fun work => simulateQ (retainedKnownQuery keep)
    (simulateQ (evaluateCells kdf world stop direction position) work)) joint
  simp only [simulateQ_map] at interpreted
  simp only [simulateQ_bind]
  refine bind_joint_view_congr (Prod.map (joinedResultView (materialPlaintextView keep left.material)) id)
    (.ok none, before) _ _ interpreted _ _ ?_
  intro allocatedLeft allocatedRight same
  exact prepare_reply_erased_congr keep kdf world stop direction position fits decode writer
    left right fields allocatedLeft allocatedRight (by simpa only [material] using same)

/-- Retain actual Single/Prefixed dispatch and map its WHOLE ordered plaintext only for selected material. -/
def initialPlaintextView {K : Type} (keep : Pqxdh.Bytes → K) (material : RawCtxSelectedMessageKey.Slot) :
    record_effects.SealPlaintextRequest → Bool × (Pqxdh.Bytes ⊕ K)
  | .Single bytes => (false, materialPlaintextView keep material (TranscriptAuthParts.absSlice bytes))
  | .Prefixed header application => (true, materialPlaintextView keep material
      (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice application))

/-- The COMPLETE actual preparation factors through W1 fields and the actual WHOLE selected-or-known request. -/
theorem initial_prepare_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (leftPlain rightPlain : record_effects.SealPlaintextRequest)
    (whole : initialPlaintextView keep left.material leftPlain = initialPlaintextView keep right.material rightPlain)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialPrepare (source := source) decode allocation writer left leftPlain).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialPrepare (source := source) decode allocation writer right rightPlain).run before)) := by
  cases leftPlain with
  | Single leftBytes =>
    cases rightPlain with
    | Single rightBytes =>
      exact initial_sealing_erased_congr keep kdf world stop direction position fits decode writer
        left right fields leftBytes rightBytes (congrArg Prod.snd whole) before
    | Prefixed header application => cases congrArg Prod.fst whole
  | Prefixed leftHeader leftApplication =>
    cases rightPlain with
    | Single rightBytes => cases congrArg Prod.fst whole
    | Prefixed rightHeader rightApplication =>
      exact prefixed_prepare_erased_congr keep kdf world stop direction position fits decode allocation writer
        left right fields (Std.Array.to_slice leftHeader) leftApplication (Std.Array.to_slice rightHeader) rightApplication
        (congrArg Prod.snd whole) before

/-- The actual original client supplies both sealPlaintext expressions from the SAME compared Pending objects. -/
theorem initial_client_erased_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (whole : initialPlaintextView keep left.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left.context) =
      initialPlaintextView keep right.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right.context))
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialClient (source := source) decode allocation writer left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialClient (source := source) decode allocation writer right).run before)) :=
  initial_prepare_erased_congr keep kdf world stop direction position fits decode allocation writer left right fields _ _ whole before

/-- The actual original client joint law retains the SAME full entering/reached views and the explicit actual whole-input relation. -/
theorem initial_client_erased_joint_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (whole : initialPlaintextView keep left.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left.context) =
      initialPlaintextView keep right.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right.context))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer right).run after)) := by
  rw [initial_client_view, initial_client_view, entering]
  exact initial_client_erased_congr keep kdf world stop direction position fits decode allocation writer
    left right fields whole _

#guard_full_output_values prefixed_prepare_erased_congr includes [material_plaintext_fits, platform_join_kept_congr, bind_joint_view_congr, prepare_reply_erased_congr]
#guard_full_output_values initial_prepare_erased_congr includes [prefixed_prepare_erased_congr, initial_sealing_erased_congr]
#guard_full_output_values initial_client_erased_joint_congr includes [initial_client_view, initial_client_erased_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_erased_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_erased_joint_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPlaintextView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPlaintextView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_previous_of_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_previous_of_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prepare_reply_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prepare_reply_erased_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_plaintext_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_plaintext_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bind_joint_view_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bind_joint_view_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_join_kept_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_join_kept_congr
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
