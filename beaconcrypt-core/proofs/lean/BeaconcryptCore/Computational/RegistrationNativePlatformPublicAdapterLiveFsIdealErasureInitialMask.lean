-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureSendStep
/-! Initial-payload masking preserves every original allocation and completion outcome through existing field and program equations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- The actual service interpreter can resume with any already reached query-local mask observation. -/
noncomputable def maskedServiceRunSeen {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (work : OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :=
  maskStampedOutcome <$>
    (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, (counter, seen), before)))

/-- A fresh observer is exactly the existing complete masked service law. -/
theorem masked_service_run_fresh {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (work : OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position work next counter false before =
      maskedServiceRun keep stamp decode crypto kdf world stop direction position work next counter before := rfl

/-- The mask is applied after the original prefix and its actual reached complete lower state. -/
theorem masked_service_seen_bind {A X K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (headWork : OracleComp ServiceSpec X) (follow : X → OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (headWork >>= follow) next counter seen before =
      ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) headWork)).run (next, (counter, seen), before)) >>=
        fun result => maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (follow result.1)
          result.2.1 result.2.2.1.1 result.2.2.1.2 result.2.2.2 := by
  simp only [maskedServiceRunSeen, simulateQ_bind, StateT.run_bind, map_bind]

/-- One common actual prefix may be followed by its internally established masked suffix laws. -/
theorem masked_service_seen_bind_congr {A X K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (headWork : OracleComp ServiceSpec X) (left right : X → OracleComp ServiceSpec A)
    (suffix : ∀ value next counter seen before,
      maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (left value) next counter seen before =ᵈ
        maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (right value) next counter seen before)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (headWork >>= left) next counter seen before =ᵈ
      maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (headWork >>= right) next counter seen before := by
  rw [masked_service_seen_bind, masked_service_seen_bind]
  apply EvalDistEq.bind_right
  intro result
  exact suffix result.1 result.2.1 result.2.2.1.1 result.2.2.1.2 result.2.2.2

/-- Pure publication commutes with the same mask and complete reached lower state. -/
theorem masked_service_seen_map {A B K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (f : A → B) (work : OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (f <$> work) next counter seen before =
      Option.map (Prod.map f id) <$>
        maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position work next counter seen before := by
  simp only [maskedServiceRunSeen, simulateQ_map, StateT.run_map, Functor.map_map,
    maskStampedOutcome, maskKnownSeen_map, Prod.map, id_eq]

/-- An original pure failure or refusal retains the actual prefix state and its current mask observation. -/
theorem masked_service_seen_pure {A K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (value : A) (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position (pure value) next counter seen before =
      pure (maskKnownSeen seen (value, (next, (counter, seen), before.1, receiveView keep before.2))) := by
  simp only [maskedServiceRunSeen, simulateQ_pure, StateT.run_pure, map_pure, maskStampedOutcome, Prod.map, id_eq]

/-- Equal actual length fields determine the original RustM Usize fields without a kept-suffix premise. -/
theorem pending_length_rust_fields {Kernel : Type}
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : initialPendingView (fun bytes => (TranscriptAuthParts.absSlice bytes).length) left =
      initialPendingView (fun bytes => (TranscriptAuthParts.absSlice bytes).length) right) :
    initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right := by
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at same ⊢
  rcases same with ⟨⟨candidate, binding, application⟩, kernel,
    ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩
  exact ⟨⟨candidate, binding, slice_length_of_abs_length _ _ application⟩, kernel,
    ⟨slice_length_of_abs_length _ _ plaintext, samePrefix, associatedData, target, sender, encoding⟩,
    logical, sequence, material⟩

/-- The existing actual record continuation depends on these original length and metadata coordinates. -/
theorem initial_record_length_program_congr {m : Type → Type} [Monad m] [LawfulMonad m] {Kernel : Type}
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer left record =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer right record := by
  have kernels : left.kernel = right.kernel := congrArg (fun value => value.2.1) fields
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  rw [kernels]
  congr 1
  apply from_record_length_congr
  exact initial_post_view core.slice.Slice.len left right fields _

/-- Every actual writer result and reached platform state follow from the same existing record program. -/
theorem erased_initial_record_length_congr {Kernel : Type}
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (record : CtxRomRecord) :
    erasedFirstRecordProgram (n := n) (source := source) (KemSK := KemSK) writer left record =
      erasedFirstRecordProgram (source := source) writer right record := by
  have program := initial_record_length_program_congr (Initial.platformWriter writer) left right fields record
  funext before
  dsimp only [erasedFirstRecordProgram]
  rw [program]

/-- Whole supplied plaintext congruence and actual metadata carry through the same complete initial-seal suffix. -/
theorem initial_sealing_fields_kept_suffix_congr {A K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (sourceDecode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (leftPlain rightPlain : Slice U8)
    (whole : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (beforeWord : SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedInitialSealing (source := source) sourceDecode writer left leftPlain beforeWord >>= follow)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedInitialSealing (source := source) sourceDecode writer right rightPlain beforeWord >>= follow)) := by
  have continuation := erased_initial_record_length_congr (n := n) (source := source) (KemSK := KemSK)
    writer left right fields
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at fields
  rcases fields with ⟨⟨candidate, binding, application⟩, kernel,
    ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩
  have context : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context left =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context right := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context,
      associatedData, sequence, sender]
  have sameWhole : materialPlaintextView keep right.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain) := by
    simpa only [material] using whole
  dsimp only [erasedInitialSealing]
  simp only [bind_assoc, simulateQ_bind]
  rw [material, context, record_seal_erased_congr keep kdf world stop direction position sourceDecode right.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context right)
    (TranscriptAuthParts.absSlice leftPlain) (TranscriptAuthParts.absSlice rightPlain) sameWhole beforeWord]
  congr 1
  funext sealed
  cases sealed.1 with
  | none => rfl
  | some record =>
      dsimp only
      rw [congrFun (continuation record)
        (recordViewedMarker (source := source) .hash (recordViewedMarker (source := source) .seal sealed.2))]

/-- The first actual known-key initial seal masks the complete original writer and every following completion effect. -/
theorem known_initial_sealing_suffix_masked {A B C Kernel : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (material : ratchet.RatchetMaterial) (known : value.material = .known material) (plaintext : Slice U8)
    (beforeWord : SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) → B) :
    (fun result => maskKnownSeen result.2.2.1.2 (project result)) <$>
      ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (erasedInitialSealing (source := source) sourceDecode writer value plaintext beforeWord >>= follow))).run
        (next, (counter, seen), before)) =ᵈ (pure none : ProbComp (Option B)) := by
  let tail : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A := fun sealed =>
    match sealed.1 with
    | none => follow (none, sealed.2)
    | some record =>
      (Prod.map some id <$> erasedFirstRecordProgram (source := source) writer value record
        (recordViewedMarker (source := source) .hash (recordViewedMarker (source := source) .seal sealed.2))) >>= follow
  have body : erasedInitialSealing (source := source) sourceDecode writer value plaintext beforeWord >>= follow =
      erasedRecordSealWord (source := source) sourceDecode (.known material)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        (TranscriptAuthParts.absSlice plaintext) beforeWord >>= tail := by
    simp only [erasedInitialSealing, known, bind_assoc]
    apply bind_congr
    intro sealed
    dsimp only [tail]
    cases sealed.1 <;> simp only [pure_bind]
  rw [body]
  exact known_record_seal_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) (TranscriptAuthParts.absSlice plaintext)
    beforeWord tail next counter seen before project

/-- Local actual metadata and kept supplied plaintext determine the masked initial seal and every retained completion suffix. -/
theorem initial_sealing_payload_suffix_masked {A K C Kernel : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (leftPlain rightPlain : Slice U8)
    (same : keep (TranscriptAuthParts.absSlice leftPlain) = keep (TranscriptAuthParts.absSlice rightPlain))
    (beforeWord : SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (safe : ∀ result, (follow result).AllQueriesSatisfy RetainedServiceQuery)
    (next : Nat) (counter : C) (seen : Bool) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (erasedInitialSealing (source := source) sourceDecode writer left leftPlain beforeWord >>= follow) next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (erasedInitialSealing (source := source) sourceDecode writer right rightPlain beforeWord >>= follow) next counter seen before := by
  have material : left.material = right.material := by
    have coordinates := fields
    simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at coordinates
    exact coordinates.2.2.2.2.2
  cases observed : left.material with
  | hidden nonce =>
      have rightMaterial : right.material = .hidden nonce := material.symm.trans observed
      have whole : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
          materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain) := by
        rw [observed, rightMaterial]
        exact congrArg Sum.inr same
      have kept := initial_sealing_fields_kept_suffix_congr keep kdf world stop direction position sourceDecode writer
        left right fields leftPlain rightPlain whole beforeWord follow
      have safeLeft := allQueriesSatisfy_bind
        (erased_initial_sealing_queries sourceDecode writer left leftPlain beforeWord) safe
      have safeRight := allQueriesSatisfy_bind
        (erased_initial_sealing_queries sourceDecode writer right rightPlain beforeWord) safe
      unfold maskedServiceRunSeen
      rw [retained_stamped_known_program_view keep fits (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
          decode crypto _ (finish_evaluate_retained kdf world stop direction position _ safeLeft),
        retained_stamped_known_program_view keep fits (pairKnownSeen stamp) (pairKnownSeen_class stamp respects)
          decode crypto _ (finish_evaluate_retained kdf world stop direction position _ safeRight), kept]
  | known value =>
      have rightMaterial : right.material = .known value := material.symm.trans observed
      let project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) →
          A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K))) :=
        Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep))))
      have first := known_initial_sealing_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position
        writer left value observed leftPlain beforeWord follow next counter seen before project
      have second := known_initial_sealing_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position
        writer right value rightMaterial rightPlain beforeWord follow next counter seen before project
      have law := first.trans second.symm
      simpa only [maskedServiceRunSeen, maskStampedOutcome, Functor.map_map, project, Function.comp_def, Prod.map, id_eq] using law

/-- The actual complete post-record publication supplies the retained suffix condition internally. -/
theorem initial_sealing_completion_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (control : pqxdh.ServerState)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (leftPlain rightPlain : Slice U8)
    (same : keep (TranscriptAuthParts.absSlice leftPlain) = keep (TranscriptAuthParts.absSlice rightPlain))
    (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (erasedInitialSealing (source := source) sourceDecode recordWriter left leftPlain beforeWord >>= fun result =>
        (erasedAfterRecord (source := source) credential writer control result.1).run result.2) next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (erasedInitialSealing (source := source) sourceDecode recordWriter right rightPlain beforeWord >>= fun result =>
        (erasedAfterRecord (source := source) credential writer control result.1).run result.2) next counter seen before := by
  exact initial_sealing_payload_suffix_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    recordWriter left right fields leftPlain rightPlain same beforeWord
    (fun result => (erasedAfterRecord (source := source) credential writer control result.1).run result.2)
    (fun result => erased_after_record_queries credential writer control result.1 result.2) next counter seen before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_length_rust_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_length_rust_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_length_program_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_length_program_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_length_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_length_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_fields_kept_suffix_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_fields_kept_suffix_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_initial_sealing_suffix_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_initial_sealing_suffix_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_payload_suffix_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_payload_suffix_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_completion_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_completion_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskedServiceRunSeen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskedServiceRunSeen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_run_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_run_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_pure

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_length_rust_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_length_program_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.from_record_length_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_post_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_length_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_record_length_program_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_fields_kept_suffix_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_length_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_initial_sealing_suffix_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_record_seal_suffix_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_payload_suffix_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_fields_kept_suffix_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_initial_sealing_suffix_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_completion_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_payload_suffix_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_record_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind includes [
  simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_bind,
  EvalDistEq.bind_right]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.masked_service_seen_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
