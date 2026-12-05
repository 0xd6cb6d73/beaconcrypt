-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureExports
/-! The approved query-local known-key mask absorbs the original remaining computation. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- A known-key escape masks the whole result of the original lossless computation. -/
theorem known_mask_constant {A : Type} (work : ProbComp A) :
    (fun result => maskKnownSeen true result) <$> work =ᵈ (pure none : ProbComp (Option A)) := by
  simpa only [maskKnownSeen, ite_true] using OracleComp.EvalDistEq.map_const work (none : Option A)

/-- A mask observation established on the actual support discards the suffix without restricting any of its outcomes. -/
theorem known_mask_on_support {A B : Type} (work : ProbComp A) (seen : A → Bool) (project : A → B)
    (known : ∀ result ∈ support work, seen result = true) :
    (fun result => maskKnownSeen (seen result) (project result)) <$> work =ᵈ (pure none : ProbComp (Option B)) := by
  have same : (fun result => maskKnownSeen (seen result) (project result)) <$> work =
      (fun _ => (none : Option B)) <$> work := by
    simp only [map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support work
    intro result member
    change pure (maskKnownSeen (seen result) (project result)) = pure (none : Option B)
    rw [known result member]
    rfl
  rw [same]
  exact OracleComp.EvalDistEq.map_const work (none : Option B)

/-- Each original dynamic callback retains an already observed known-key seal in the paired stamp. -/
theorem dynamic_known_seen_support {C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (result : AdaptiveCtxDynamicKnownKeys.Spec.Range query ×
      ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))
    (member : result ∈ support ((stampedReduction (pairKnownSeen stamp) decode crypto query).run ((counter, true), before))) :
    result.2.1.2 = true := by
  simp only [stampedReduction, StateT.run, bind_pure_comp] at member
  rcases OracleComp.mem_support_map_peel _ _ member with ⟨actual, present, reached⟩
  rw [reached]
  exact knownSeen_sticky query

/-- The original allocation compiler retains an already observed known-key seal for selected and known calls alike. -/
theorem compiled_known_seen_support {C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (query : Known.Spec.Domain) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (result : Known.Spec.Range query ×
      (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))))
    (member : result ∈ support ((stampedKnownReduction (pairKnownSeen stamp) decode crypto query).run
      (next, (counter, true), before))) : result.2.2.1.2 = true := by
  have map_apply {A B S : Type} (f : A → B) (work : StateT S ProbComp A) (state : S) :
      (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state :=
    StateT.run_map f work state
  cases query with
  | inl selected =>
    simp only [stampedKnownReduction, Known.compiler, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      StateT.run, StateT.mk, bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply,
      stampedReduction, Functor.map_map] at member
    rcases OracleComp.mem_support_map_peel _ _ member with ⟨actual, present, reached⟩
    rw [reached]
    rfl
  | inr known =>
    simp only [stampedKnownReduction, Known.compiler, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      StateT.run, StateT.mk, bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply,
      stampedReduction, Functor.map_map] at member
    rcases OracleComp.mem_support_map_peel _ _ member with ⟨actual, present, reached⟩
    rw [reached]
    rfl

/-- A selected call never creates the known-key flag in the original allocation compiler. -/
theorem compiled_selected_seen_support {C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (selected : ReceiveSpec.Domain) (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (result : ReceiveSpec.Range selected ×
      (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))))
    (member : result ∈ support ((stampedKnownReduction (pairKnownSeen stamp) decode crypto (.inl selected)).run
      (next, (counter, seen), before))) : result.2.2.1.2 = seen := by
  have map_apply {A B S : Type} (f : A → B) (work : StateT S ProbComp A) (state : S) :
      (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state :=
    StateT.run_map f work state
  simp only [stampedKnownReduction, Known.compiler, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
    StateT.run, StateT.mk, bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply,
    stampedReduction, Functor.map_map] at member
  rcases OracleComp.mem_support_map_peel _ _ member with ⟨actual, present, reached⟩
  rw [reached]
  change (seen || false) = seen
  exact Bool.or_false seen

/-- A known call creates the flag exactly for its original SourceSeal constructor. -/
theorem compiled_known_flag_support {C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (known : Known.Input) (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (result : Known.KnownSpec.Range known ×
      (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))))
    (member : result ∈ support ((stampedKnownReduction (pairKnownSeen stamp) decode crypto (.inr known)).run
      (next, (counter, seen), before))) : result.2.2.1.2 = (seen || sealFlag known.request) := by
  have map_apply {A B S : Type} (f : A → B) (work : StateT S ProbComp A) (state : S) :
      (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state :=
    StateT.run_map f work state
  simp only [stampedKnownReduction, Known.compiler, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
    StateT.run, StateT.mk, bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply,
    stampedReduction, Functor.map_map] at member
  rcases OracleComp.mem_support_map_peel _ _ member with ⟨actual, present, reached⟩
  rw [reached]
  rfl

/-- The actual compiler keeps an observed known-key seal through every remaining finite Known program. -/
theorem program_known_seen_support {A C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp Known.Spec A) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (result : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))))
    (member : result ∈ support ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto) work).run
      (next, (counter, true), before))) : result.2.2.1.2 = true := by
  induction work using OracleComp.inductionOn generalizing next counter before with
  | pure value =>
    change result ∈ support (pure (value, next, (counter, true), before) : ProbComp _) at member
    have reached := OracleComp.eq_of_mem_support_pure (value, next, (counter, true), before) member
    rw [reached]
  | query_bind query follow ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at member
    rcases OracleComp.mem_support_bind_peel _ _ member with ⟨actual, present, continued⟩
    have seen := compiled_known_seen_support stamp decode crypto query next counter before actual present
    rcases actual with ⟨answer, allocated, ⟨⟨current, observed⟩, reached⟩⟩
    change observed = true at seen
    cases seen
    exact ih answer allocated current reached continued

/-- After a known-key seal, the original suffix may have arbitrary effects and replies; its approved masked law is constant. -/
theorem program_known_masked {A B C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp Known.Spec A) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) → B) :
    (fun result => maskKnownSeen result.2.2.1.2 (project result)) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto) work).run
          (next, (counter, true), before)) =ᵈ (pure none : ProbComp (Option B)) := by
  apply known_mask_on_support
  intro result member
  exact program_known_seen_support stamp decode crypto work next counter before result member

/-- The approved mask discards the original first known-key seal and its arbitrary actual continuation. -/
theorem first_known_seal_masked {A B C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (known : Known.Input) (seals : sealFlag known.request = true)
    (follow : Known.KnownSpec.Range known → OracleComp Known.Spec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) → B) :
    (fun result => maskKnownSeen result.2.2.1.2 (project result)) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          ((Known.Spec.query (.inr known) : OracleComp Known.Spec _) >>= follow)).run
          (next, (counter, seen), before)) =ᵈ (pure none : ProbComp (Option B)) := by
  apply known_mask_on_support
  intro result member
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at member
  rcases OracleComp.mem_support_bind_peel _ _ member with ⟨actual, present, continued⟩
  have observed := compiled_known_flag_support stamp decode crypto known next counter seen before actual present
  rw [seals, Bool.or_true] at observed
  rcases actual with ⟨answer, allocated, ⟨⟨current, flag⟩, reached⟩⟩
  change flag = true at observed
  cases observed
  exact program_known_seen_support stamp decode crypto (follow answer) allocated current reached result continued

/-- The mask's failure event is exactly the original query-local known-key flag. -/
theorem maskKnownSeen_isNone {A : Type} (seen : Bool) (result : A) :
    (maskKnownSeen seen result).isNone = seen := by
  cases seen <;> rfl

/-- Actual known-material Word sealing and its complete ServiceSpec continuation have the constant approved masked law. -/
theorem known_record_seal_suffix_masked {A B C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (material : ratchet.RatchetMaterial)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (beforeWord : SlotViewType n source P KemSK)
    (follow : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) → B) :
    (fun result => maskKnownSeen result.2.2.1.2 (project result)) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (erasedRecordSealWord (source := source) sourceDecode (.known material) context plaintext beforeWord >>= follow))).run
          (next, (counter, seen), before)) =ᵈ (pure none : ProbComp (Option B)) := by
  let input : Known.Input :=
    ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey material, sourceDecode,
      .inl (.inr (.inr ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material,
        context, plaintext⟩))⟩
  let tail : Option CtxRomRecord → OracleComp Known.Spec A := fun reply =>
    simulateQ (evaluateCells kdf world stop direction position)
      (follow (reply, match reply with
        | none => beforeWord
        | some record => afterViewedRecordSeal (source := source) (.known material) context record beforeWord))
  have body : simulateQ (evaluateCells kdf world stop direction position)
      (erasedRecordSealWord (source := source) sourceDecode (.known material) context plaintext beforeWord >>= follow) =
      ((Known.Spec.query (.inr input) : OracleComp Known.Spec _) >>= tail) := by
    simp only [erasedRecordSealWord, bind_assoc, pure_bind, simulateQ_bind]
    rw [evaluate_ctx]
    rfl
  rw [body]
  exact first_known_seal_masked stamp decode crypto input rfl tail next counter seen before project

/-- The original successful-only raw-seal charge and every actual following effect remain under the known-key mask. -/
theorem known_raw_seal_suffix_masked {A B C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (material : ratchet.RatchetMaterial)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (beforeWord : SlotViewType n source P KemSK)
    (follow : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) → B) :
    (fun result => maskKnownSeen result.2.2.1.2 (project result)) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((erasedRecordRawSeal (source := source) sourceDecode (.known material) context plaintext).run beforeWord >>= follow))).run
          (next, (counter, seen), before)) =ᵈ (pure none : ProbComp (Option B)) := by
  let charged : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A := fun head =>
    follow (head.1, match head.1 with
      | none => head.2
      | some _ => recordRawSealViewedState (source := source) head.2)
  have body : (erasedRecordRawSeal (source := source) sourceDecode (.known material) context plaintext).run beforeWord >>= follow =
      erasedRecordSealWord (source := source) sourceDecode (.known material) context plaintext beforeWord >>= charged := by
    simp only [erasedRecordRawSeal, StateT.run, bind_map_left]
    rfl
  rw [body]
  exact known_record_seal_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position material
    context plaintext beforeWord charged next counter seen before project

/-- An admitted actual known-material record seal masks every writer outcome, ALL frames and the complete reached Word/P suffix. -/
theorem known_sealing_suffix_masked {A B C : Type}
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (material : ratchet.RatchetMaterial)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sequence : U64) (context : RawCtxSourceSend.SealContext)
    (admitted : context.associatedData.length = 151)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (beforeWord : SlotViewType n source P KemSK)
    (follow : ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      SlotViewType n source P KemSK) → OracleComp ServiceSpec A)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (project : A × (Nat × ((C × Bool) × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) → B) :
    (fun result => maskKnownSeen result.2.2.1.2 (project result)) <$>
        ((simulateQ (stampedKnownReduction (pairKnownSeen stamp) decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((erasedRecordSealing (source := source) sourceDecode reserve ⟨.known material, sequence, context⟩).run past).run
              beforeWord) >>= follow))).run (next, (counter, seen), before)) =ᵈ (pure none : ProbComp (Option B)) := by
  let tail : Option CtxRomRecord × SlotViewType n source P KemSK → OracleComp ServiceSpec A := fun head =>
    match head.1 with
    | none => follow ((none, past), head.2)
    | some record => ((erasedRecordWriter (source := source) reserve
        ⟨sequence, context.senderId, record.encode⟩).run past).run head.2 >>= follow
  have body : (((erasedRecordSealing (source := source) sourceDecode reserve ⟨.known material, sequence, context⟩).run past).run
      beforeWord) >>= follow =
      (erasedRecordRawSeal (source := source) sourceDecode (.known material)
        (Records.rawSealContext sequence context admitted) context.plaintext).run beforeWord >>= tail := by
    simp only [erasedRecordSealing, StateT.run, dite_eq_left admitted, bind_assoc]
    apply bind_congr
    intro head
    dsimp only [tail]
    cases head.1 with
    | none => simp only [pure_bind]
    | some record => rfl
  rw [body]
  exact known_raw_seal_suffix_masked stamp decode sourceDecode crypto kdf world stop direction position material
    (Records.rawSealContext sequence context admitted) context.plaintext beforeWord tail next counter seen before project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_constant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_on_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_on_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.dynamic_known_seen_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.dynamic_known_seen_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_known_seen_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_known_seen_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_seen_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_seen_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_selected_seen_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_selected_seen_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_known_flag_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_known_flag_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_known_seal_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_known_seal_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_isNone' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen_isNone

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_record_seal_suffix_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_record_seal_suffix_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_raw_seal_suffix_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_raw_seal_suffix_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_sealing_suffix_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_sealing_suffix_masked

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_constant includes [
  OracleComp.EvalDistEq.map_const]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_on_support includes [
  OracleComp.bind_congr_of_forall_mem_support,
  OracleComp.EvalDistEq.map_const]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.dynamic_known_seen_support includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_sticky]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_seen_support includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_known_seen_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_mask_on_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_seen_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_known_seal_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.compiled_known_flag_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.program_known_seen_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_record_seal_suffix_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_known_seal_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_ctx]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_raw_seal_suffix_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_record_seal_suffix_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_sealing_suffix_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_raw_seal_suffix_masked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
