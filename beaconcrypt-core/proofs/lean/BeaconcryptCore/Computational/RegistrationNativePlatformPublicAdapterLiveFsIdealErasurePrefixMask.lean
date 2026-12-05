-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialMask
/-! The original prefix allocator is shared before the masked initial sealing suffix, including checked overflow and every Rust outcome. -/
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

/-- The literal original successful join buffer at the checked total capacity. -/
def prefixJoinedBuffer (first second : Slice U8) (capacity : Usize)
    (length : first.val.length + second.val.length = capacity.val) : alloc.vec.Vec U8 :=
  ⟨first.val ++ second.val, by rw [List.length_append, length]; scalar_tac⟩

/-- The original join buffer contains the two actual source slices in order. -/
theorem prefix_joined_buffer_abs (first second : Slice U8) (capacity : Usize)
    (length : first.val.length + second.val.length = capacity.val) :
    TranscriptAuthParts.absSlice (prefixJoinedBuffer first second capacity length) =
      TranscriptAuthParts.absSlice first ++ TranscriptAuthParts.absSlice second := by
  simp only [prefixJoinedBuffer, TranscriptAuthParts.absSlice, List.map_append]

/-- The original allocator reply determines the actual failure, refusal or literal joined buffer. -/
def prefixAllocationReply (first second : Slice U8) (capacity : Usize)
    (length : first.val.length + second.val.length = capacity.val)
    (allocated : RustM (core.result.Result Unit E)) : RustM (Option (alloc.vec.Vec U8)) := do
  let reply ← allocated
  match reply with
  | .Err _ => .ok none
  | .Ok _ => .ok (some (prefixJoinedBuffer first second capacity length))

/-- Existing source join equality lifts the SAME empty-buffer allocation and reached platform state. -/
theorem platform_prefix_join_shared
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (first second : Slice U8) (capacity : Usize)
    (length : first.val.length + second.val.length = capacity.val) (before : SlotViewType n source P KemSK) :
    (erasedPlatformWork (source := source) ((AdapterSealJoinBytes.join allocation first second).run)).run before =
      (fun result => (prefixAllocationReply first second capacity length result.1, result.2)) <$>
        (erasedPlatformWork (source := source) (allocation (Slice.new U8) capacity)).run before := by
  have joint := AdapterSealJoinBytes.shared_run allocation first second capacity length (viewedPlatform (source := source) before)
  have lifted := congrArg (fun work => simulateQ ctxQueries (simulateQ Known.coin work)) joint
  simp only [simulateQ_map] at lifted
  have mapped := congrArg (Functor.map (fun result =>
    (result.1, replaceViewedPlatform (source := source) result.2 before))) lifted
  simp only [erasedPlatformWork, StateT.run, Functor.map_map, prefixAllocationReply, prefixJoinedBuffer] at mapped ⊢
  convert mapped using 1

/-- Checked overflow remains the original pure refusal before any platform callback. -/
theorem platform_prefix_join_overflow
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (first second : Slice U8) (overflow : Usize.max < first.val.length + second.val.length)
    (before : SlotViewType n source P KemSK) :
    (erasedPlatformWork (source := source) ((AdapterSealJoinBytes.join allocation first second).run)).run before =
      pure (.ok none, before) := by
  have joint := AdapterSealJoinBytesOverflow.shared_run allocation first second overflow (viewedPlatform (source := source) before)
  have lifted := congrArg (fun work => simulateQ ctxQueries (simulateQ Known.coin work)) joint
  have mapped := congrArg (Functor.map (fun result =>
    (result.1, replaceViewedPlatform (source := source) result.2 before))) lifted
  simpa only [erasedPlatformWork, StateT.run, simulateQ_pure, map_pure, replaceViewedPlatform, viewedPlatform] using mapped

/-- Every actual allocator result feeds the initial mask through its SAME reached platform/Word state. -/
theorem prefix_prepare_reply_payload_masked {A K C Kernel : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (first leftSecond rightSecond : Slice U8) (capacity : Usize)
    (leftLength : first.val.length + leftSecond.val.length = capacity.val)
    (rightLength : first.val.length + rightSecond.val.length = capacity.val)
    (whole : keep (TranscriptAuthParts.absSlice first ++ TranscriptAuthParts.absSlice leftSecond) =
      keep (TranscriptAuthParts.absSlice first ++ TranscriptAuthParts.absSlice rightSecond))
    (allocated : RustM (core.result.Result Unit E) × SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (safe : ∀ result, (follow result).AllQueriesSatisfy RetainedServiceQuery)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (erasedPrepareReply (source := source) sourceDecode writer left
        (prefixAllocationReply first leftSecond capacity leftLength allocated.1, allocated.2) >>= follow)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (erasedPrepareReply (source := source) sourceDecode writer right
        (prefixAllocationReply first rightSecond capacity rightLength allocated.1, allocated.2) >>= follow)
      next counter seen before := by
  have previous : left.state.candidate.previous_state = right.state.candidate.previous_state :=
    congrArg (fun value => value.previous_state) (congrArg (fun value => value.1.1) fields)
  rcases allocated with ⟨allocated, reached⟩
  cases allocated with
  | fail error => exact EvalDistEq.refl _
  | div => exact EvalDistEq.refl _
  | ok reply =>
      cases reply with
      | Err error =>
          simp only [prefixAllocationReply, bind_tc_ok, erasedPrepareReply, previous]
          exact EvalDistEq.refl _
      | Ok success =>
          change maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
              (erasedInitialSealing (source := source) sourceDecode writer left
                (prefixJoinedBuffer first leftSecond capacity leftLength) reached >>= follow) next counter seen before =ᵈ
            maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
              (erasedInitialSealing (source := source) sourceDecode writer right
                (prefixJoinedBuffer first rightSecond capacity rightLength) reached >>= follow) next counter seen before
          apply initial_sealing_payload_suffix_masked keep stamp respects decode sourceDecode crypto kdf world stop
            direction position fits writer left right fields _ _ _ reached follow safe next counter seen before
          simpa only [prefix_joined_buffer_abs] using whole

/-- The actual checked sum chooses a common allocator or the original overflow refusal before sealing. -/
theorem prefix_join_prepare_payload_masked {A K C Kernel : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (first leftSecond rightSecond : Slice U8)
    (whole : keep (TranscriptAuthParts.absSlice first ++ TranscriptAuthParts.absSlice leftSecond) =
      keep (TranscriptAuthParts.absSlice first ++ TranscriptAuthParts.absSlice rightSecond))
    (beforeWord : SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (safe : ∀ result, (follow result).AllQueriesSatisfy RetainedServiceQuery)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedPlatformWork (source := source) ((AdapterSealJoinBytes.join allocation first leftSecond).run)).run beforeWord >>=
        fun allocated => erasedPrepareReply (source := source) sourceDecode writer left allocated >>= follow)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedPlatformWork (source := source) ((AdapterSealJoinBytes.join allocation first rightSecond).run)).run beforeWord >>=
        fun allocated => erasedPrepareReply (source := source) sourceDecode writer right allocated >>= follow)
      next counter seen before := by
  have lengths : first.val.length + leftSecond.val.length = first.val.length + rightSecond.val.length := by
    simpa only [List.length_append, TranscriptAuthParts.absSlice, List.length_map] using fits_length fits whole
  obtain ⟨addition, _run, size⟩ := Transport.checked_add_exact first.len leftSecond.len
  cases addition with
  | none =>
      have overflow : Usize.max < first.val.length + leftSecond.val.length := by
        simp only [Transport.absLength, Slice.len_val, Slice.length, UScalar.max_USize_eq] at size
        by_cases admitted : first.val.length + leftSecond.val.length ≤ Usize.max
        · rw [ite_eq_left admitted] at size
          contradiction
        · exact Nat.lt_of_not_ge admitted
      have otherOverflow : Usize.max < first.val.length + rightSecond.val.length := by rwa [← lengths]
      rw [platform_prefix_join_overflow allocation first leftSecond overflow beforeWord,
        platform_prefix_join_overflow allocation first rightSecond otherOverflow beforeWord]
      have previous : left.state.candidate.previous_state = right.state.candidate.previous_state :=
        congrArg (fun value => value.previous_state) (congrArg (fun value => value.1.1) fields)
      simp only [pure_bind, erasedPrepareReply, previous]
      exact EvalDistEq.refl _
  | some capacity =>
      have length : first.val.length + leftSecond.val.length = capacity.val := by
        simp only [Transport.absLength, Slice.len_val, Slice.length] at size
        split at size
        · exact (Option.some.inj size).symm
        · contradiction
      have otherLength : first.val.length + rightSecond.val.length = capacity.val := lengths.symm.trans length
      rw [platform_prefix_join_shared allocation first leftSecond capacity length beforeWord,
        platform_prefix_join_shared allocation first rightSecond capacity otherLength beforeWord]
      simp only [bind_map_left]
      apply masked_service_seen_bind_congr keep stamp decode crypto kdf world stop direction position
      intro allocated next counter seen before
      exact prefix_prepare_reply_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position
        fits writer left right fields first leftSecond rightSecond capacity length otherLength whole allocated follow safe
        next counter seen before

/-- The original prefixed preparation keeps the common allocator and its actual full reached state internally. -/
theorem prefixed_prepare_payload_masked {A K C Kernel : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (header : Std.Array U8 8#usize) (leftApplication rightApplication : Slice U8)
    (whole : keep (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice leftApplication) =
      keep (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice rightApplication))
    (beforeWord : SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (safe : ∀ result, (follow result).AllQueriesSatisfy RetainedServiceQuery)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedInitialPrepare (source := source) sourceDecode allocation writer left (.Prefixed header leftApplication)).run
        beforeWord >>= follow) next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedInitialPrepare (source := source) sourceDecode allocation writer right (.Prefixed header rightApplication)).run
        beforeWord >>= follow) next counter seen before := by
  simp only [erasedInitialPrepare, StateT.run, bind_assoc]
  exact prefix_join_prepare_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position
    fits allocation writer left right fields (Std.Array.to_slice header) leftApplication rightApplication whole
    beforeWord follow safe next counter seen before

/-- The actual whole request bytes; this view contains no guessed material classification. -/
def initialRequestPlaintext : record_effects.SealPlaintextRequest → Pqxdh.Bytes
  | .Single bytes => TranscriptAuthParts.absSlice bytes
  | .Prefixed header application => TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice application

/-- The original client chooses its own Single/Prefixed request and supplies all allocation branches internally. -/
theorem initial_client_payload_masked {A K C Kernel : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (whole : keep (initialRequestPlaintext (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left.context)) =
      keep (initialRequestPlaintext (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right.context)))
    (beforeWord : SlotViewType n source P KemSK)
    (follow : Initial.Result Kernel × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (safe : ∀ result, (follow result).AllQueriesSatisfy RetainedServiceQuery)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedInitialClient (source := source) sourceDecode allocation writer left).run beforeWord >>= follow)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedInitialClient (source := source) sourceDecode allocation writer right).run beforeWord >>= follow)
      next counter seen before := by
  have samePrefix : left.context.prefix = right.context.prefix := by
    have coordinates := fields
    simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at coordinates
    exact coordinates.2.2.1.2.1
  cases selected : left.context.prefix with
  | none =>
      have other : right.context.prefix = none := samePrefix.symm.trans selected
      have kept : keep (TranscriptAuthParts.absSlice left.context.plaintext) =
          keep (TranscriptAuthParts.absSlice right.context.plaintext) := by
        simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, selected, other,
          initialRequestPlaintext] using whole
      simpa only [erasedInitialClient, RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext,
        selected, other, erasedInitialPrepare, StateT.run] using
        initial_sealing_payload_suffix_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position
          fits writer left right fields left.context.plaintext right.context.plaintext kept beforeWord follow safe
          next counter seen before
  | some header =>
      have other : right.context.prefix = some header := samePrefix.symm.trans selected
      have kept : keep (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice left.context.plaintext) =
          keep (TranscriptAuthParts.absSlice (Std.Array.to_slice header) ++ TranscriptAuthParts.absSlice right.context.plaintext) := by
        simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, selected, other,
          initialRequestPlaintext] using whole
      simpa only [erasedInitialClient, RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext,
        selected, other] using
        prefixed_prepare_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position
          fits allocation writer left right fields header left.context.plaintext right.context.plaintext kept
          beforeWord follow safe next counter seen before

/-- The complete original initial client and publication supply every retained suffix obligation internally. -/
theorem complete_initial_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (control : pqxdh.ServerState)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : initialPendingView core.slice.Slice.len left = initialPendingView core.slice.Slice.len right)
    (whole : keep (initialRequestPlaintext (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left.context)) =
      keep (initialRequestPlaintext (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right.context)))
    (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedCompleteInitial (source := source) sourceDecode allocation recordWriter credential writer control left).run beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedCompleteInitial (source := source) sourceDecode allocation recordWriter credential writer control right).run beforeWord)
      next counter seen before := by
  simp only [erasedCompleteInitial, StateT.run_bind]
  exact initial_client_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    allocation recordWriter left right fields whole beforeWord
    (fun result => (erasedAfterRecord (source := source) credential writer control result.1).run result.2)
    (fun result => erased_after_record_queries credential writer control result.1 result.2) next counter seen before

/-- The approved forall-key premise supplies suffix length without asking for a kept suffix. -/
theorem payload_agree_length {K : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (left right : Pqxdh.Bytes) (agree : PayloadAgree keep left right) : left.length = right.length := by
  have length := fits_length fits (agree 0)
  simp only [List.length_append] at length
  exact Nat.add_left_cancel length

/-- The actual initializer derives its metadata and whole request from the payload-only premise on every born outcome. -/
theorem after_schedule_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (control : pqxdh.ServerState)
    (left right : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : left.candidate = right.candidate) (binding : left.binding = right.binding)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left.application) (TranscriptAuthParts.absSlice right.application))
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot) (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedAfterSchedule (source := source) sourceDecode allocation recordWriter credential writer control
        (initialPending left born)).run beforeWord) next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedAfterSchedule (source := source) sourceDecode allocation recordWriter credential writer control
        (initialPending right born)).run beforeWord) next counter seen before := by
  have application : core.slice.Slice.len left.application = core.slice.Slice.len right.application :=
    slice_length_of_abs_length _ _ (payload_agree_length keep direction position fits _ _ agree)
  rcases born with ⟨program, material⟩
  rcases initial_pending_registration_exact left (program, material) with
    ⟨leftBound, leftBinding, leftBytes, leftNormal⟩
  rcases initial_pending_registration_exact right (program, material) with
    ⟨rightBound, rightBinding, _rightBytes, rightNormal⟩
  have bounds : leftBound = rightBound := by
    rw [candidate] at leftBinding
    exact RustM.ok.inj (leftBinding.symm.trans rightBinding)
  cases bounds
  rw [leftNormal, rightNormal]
  cases program with
  | fail error => exact EvalDistEq.refl _
  | div => exact EvalDistEq.refl _
  | ok kernel =>
    apply complete_initial_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position
      fits allocation recordWriter credential writer control _ _ _ _ beforeWord next counter seen before
    · simp only [initialPendingView, serverRecordView, frameContextView, candidate, binding, application]
    · change keep (PqxdhRefinement.absBytes leftBound.bytes ++ TranscriptAuthParts.absSlice left.application) =
        keep (PqxdhRefinement.absBytes leftBound.bytes ++ TranscriptAuthParts.absSlice right.application)
      rw [leftBytes]
      exact agree left.candidate.key_id.val

/-- The total original service computes its own material and all charged schedule effects before the masked continuation. -/
theorem build_service_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (control : pqxdh.ServerState)
    (reference : RegistrationNativeSecretWord.Key) (left right : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : left.candidate = right.candidate) (binding : left.binding = right.binding)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left.application) (TranscriptAuthParts.absSlice right.application))
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedBuildService (source := source) kdf sourceDecode allocation recordWriter credential writer control reference left).run beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedBuildService (source := source) kdf sourceDecode allocation recordWriter credential writer control reference right).run beforeWord)
      next counter seen before := by
  unfold maskedServiceRunSeen
  simp only [erasedBuildService, StateT.run_bind, simulateQ_bind]
  rw [initial_schedule_result_exact, initial_schedule_result_exact]
  cases equation : initialBirth kdf world direction position (beforeWord.1.1.2.2.2.1 reference) with
  | none => exact EvalDistEq.refl _
  | some born =>
    exact after_schedule_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position
      fits allocation recordWriter credential writer control left right candidate binding agree born _ next counter seen before

#guard_full_output_values prefix_joined_buffer_abs includes [prefixJoinedBuffer]
#guard_full_output_values platform_prefix_join_shared includes [AdapterSealJoinBytes.shared_run]
#guard_full_output_values platform_prefix_join_overflow includes [AdapterSealJoinBytesOverflow.shared_run]
#guard_full_output_values prefix_prepare_reply_payload_masked includes [initial_sealing_payload_suffix_masked]
#guard_full_output_values prefix_join_prepare_payload_masked includes [platform_prefix_join_shared, platform_prefix_join_overflow]
#guard_full_output_values prefixed_prepare_payload_masked includes [prefix_join_prepare_payload_masked]
#guard_full_output_values initial_client_payload_masked includes [prefixed_prepare_payload_masked]
#guard_full_output_values complete_initial_payload_masked includes [erased_after_record_queries, initial_client_payload_masked]
#guard_full_output_values payload_agree_length includes [fits_length]
#guard_full_output_values after_schedule_payload_masked includes [initial_pending_registration_exact, complete_initial_payload_masked]
#guard_full_output_values build_service_payload_masked includes [initial_schedule_result_exact, after_schedule_payload_masked]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixJoinedBuffer' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms prefixJoinedBuffer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefix_joined_buffer_abs' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms prefix_joined_buffer_abs
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixAllocationReply' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms prefixAllocationReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_prefix_join_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms platform_prefix_join_shared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_prefix_join_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms platform_prefix_join_overflow
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefix_prepare_reply_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms prefix_prepare_reply_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefix_join_prepare_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms prefix_join_prepare_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms prefixed_prepare_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialRequestPlaintext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms initialRequestPlaintext
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms initial_client_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_agree_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms payload_agree_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_schedule_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms after_schedule_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_service_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.complete_initial_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms complete_initial_payload_masked
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
