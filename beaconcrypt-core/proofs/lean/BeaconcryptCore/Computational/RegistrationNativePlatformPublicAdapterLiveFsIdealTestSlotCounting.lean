-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord

/-! Local actual CTX instrumentation counts selected and known-key seals on their original query boundaries. Cell steps, ambient work and platform callbacks retain the same counters; a hidden seal contributes exactly its one selected call before any optional result or frame publication. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countCtx countStamp count_result)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK R A B : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (change : X → Y) (work : StateT S m X) (before : S) :
    (change <$> work) before = (fun actual => (change actual.1, actual.2)) <$> work before := by
  change (change <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = work before >>= fun actual => next actual.1 actual.2 := rfl

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

/-- The actual Known compiler and counted lower call retain the exact query-class count on the same supported result. -/
theorem known_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (query : Known.Spec.Domain) (before : Nat × (R × Counts))
    (result : Known.Spec.Range query × (Nat × (R × Counts)))
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith
      (countCtx implementation) query).run before)) :
    result.2.2.2 = match query with
      | .inl selected => countStamp (.inl selected) before.2.2
      | .inr known => countStamp (.inr ⟨before.1, known.key, known.decode, known.request⟩) before.2.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith, stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  cases query with
  | inl selected =>
      simp only [Known.compiler, StateT.run, bind_pure_comp, simulateQ_map,
        simulateQ_spec_query, map_apply, support_map] at called
      obtain ⟨lower, ran, rfl⟩ := called
      exact (count_result implementation (.inl selected) before.2 lower ran).2
  | inr known =>
      simp only [Known.compiler, StateT.run, bind_pure_comp, simulateQ_map,
        simulateQ_spec_query, map_apply, support_map] at called
      obtain ⟨lower, ran, rfl⟩ := called
      exact (count_result implementation (.inr ⟨before.1, known.key, known.decode, known.request⟩) before.2 lower ran).2

/-- The selected hidden-material request contributes exactly one selected seal and no known-key seal, on every optional outcome. -/
theorem hidden_seal_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : Nat × (R × Counts)) (result : Option CtxRomRecord × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith (countCtx implementation))
      (Material.sealingCall decode (.hidden nonce) context plaintext)).run before)) :
    result.2.2.2 = (before.2.2.1 + 1, before.2.2.2) := by
  rw [Material.sealingCall, simulateQ_spec_query] at reached
  have actual := known_counts implementation (.inl (.inl (.inr (.inr ⟨nonce, context, plaintext⟩)))) before result reached
  simpa only [countStamp, AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal,
    ite_true, Nat.add_zero] using actual

/-- Arbitrary original ambient programs contribute no seal count while retaining their actual lower-state outcomes. -/
theorem ambient_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (work : ProbComp A) (before : Nat × (R × Counts))
    (result : A × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith (countCtx implementation))
      (simulateQ Known.coin work)).run before)) : result.2.2.2 = before.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, Known.coin, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have actual := known_counts implementation (.inl (.inl (.inl query))) before middle called
      have same : middle.2.2.2 = before.2.2 := by
        simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp_coin] using actual
      exact (ih middle.1 middle.2 result continued).trans same

variable {E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
variable (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)

/-- The actual fixed-world step is pure at the cell layer and retains every original counted lower coordinate. -/
theorem cell_step_run (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (lineage : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (before : Nat × (R × Counts)) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation) (.inl (.step lineage index))).run before =
        pure (slotAt cfg.setup.source world direction position lineage index, before) := by
  change (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith (countCtx implementation))
    (pure (slotAt cfg.setup.source world direction position lineage index))).run before = _
  rw [simulateQ_pure, StateT.run_pure]

/-- Actual lineage derivation keeps the complete original KDF charge and makes no counted CTX call. -/
theorem derive_run (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (lineage : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (before : State n source P KemSK) (lower : Nat × (R × Counts)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) ((Records.derive (lineage, .lineage index)).run before)).run lower =
        pure ((((lineage, .lineage (index + 1)), slotAt cfg.setup.source world direction position lineage index),
          Records.chargeNative .kdf before), lower) := by
  rfl

/-- Literal CTX work crosses the original cell layer unchanged, with the same full counted lower run. -/
theorem ctx_run (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (work : OracleComp Known.Spec A) (before : Nat × (R × Counts)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (simulateQ ctxQueries work)).run before =
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith (countCtx implementation)) work).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith, QueryImpl.simulateQ_compose, evaluate_ctx]

/-- Actual arbitrary platform outcomes retain both seal counters and the original produced-frame journal. -/
theorem platform_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (work : StateT P ProbComp A) (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (A × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((platformWork work).run before)).run lower)) :
    result.2.2.2 = lower.2.2 ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  simp only [platformWork, nativeWork, StateT.run, simulateQ_map, map_apply, Functor.map_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  change actual ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)))).run lower) at called
  rw [ctx_run] at called
  exact ⟨ambient_counts implementation _ lower actual called, rfl⟩

/-- Actual typed hidden sealing commits only its primitive update and counts the same single selected request. -/
theorem record_hidden_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (Option CtxRomRecord × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((recordSealWord decode (.hidden nonce) context plaintext).run before)).run lower)) :
    result.2.2.2 = (lower.2.2.1 + 1, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  rw [recordSealWord, world_work_run] at reached
  simp only [recordSealWorld, StateT.run, bind_pure_comp, Functor.map_map,
    simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  change actual ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (simulateQ ctxQueries (Material.sealingCall decode (.hidden nonce) context plaintext))).run lower) at called
  rw [ctx_run] at called
  refine ⟨hidden_seal_counts implementation decode nonce context plaintext lower actual called, ?_⟩
  dsimp only
  cases actual.1 <;> rfl

/-- The actual unfiltered hidden raw seal contributes its selected query and retains the produced journal, even when it returns no record. -/
theorem raw_hidden_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : (Option CtxRomRecord × State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) ((Records.rawSealWord decode (.hidden nonce) context plaintext).run before)).run lower)) :
    result.2.2.2 = (lower.2.2.1 + 1, lower.2.2.2) ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  simp only [Records.rawSealWord, StateT.run, simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have fields := record_hidden_counts cfg world stop direction position implementation decode nonce context plaintext
    before lower actual called
  refine ⟨fields.1, ?_⟩
  dsimp only
  cases actual.1.1 <;> exact fields.2


/-- The actual writer appends its one attempted frame after every platform result while making no counted seal. -/
theorem writer_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) (((Records.writer reserve frame).run past).run before)).run lower)) :
    result.2.2.2 = lower.2.2 ∧ result.1.1.2 = past ++ [frame] ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  simp only [Records.writer, StateT.run, simulateQ_map, map_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have fields := platform_counts cfg world stop direction position implementation
    (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before lower actual called
  exact ⟨fields.1, rfl, fields.2⟩

private theorem sealing_run (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (((Records.sealing decode reserve input).run past).run before)).run lower =
      if admitted : input.context.associatedData.length = 151 then do
        let head ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
          (countCtx implementation)) ((Records.rawSealWord decode input.material
            (Records.rawSealContext input.sequence input.context admitted) input.context.plaintext).run before)).run lower
        match head.1.1 with
        | none => pure (((none, past), head.1.2), head.2)
        | some record => (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
            (countCtx implementation)) (((Records.writer reserve
              ⟨input.sequence, input.context.senderId, record.encode⟩).run past).run head.1.2)).run head.2
      else pure (((none, past), Records.chargeNative .sealing before), lower) := by
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [Records.sealing, StateT.run, dite_eq_left admitted, simulateQ_bind, bind_apply]
    apply bind_congr
    intro head
    cases reply : head.1.1 with
    | none => simp only [simulateQ_pure, pure_apply]
    | some record => rfl
  · simp only [Records.sealing, StateT.run, dite_eq_right admitted, simulateQ_pure, pure_apply]

/-- The actual hidden sealing callback emits at most one selected seal, no known-key seal and at most one paired attempted frame, including every refusal and failure. -/
theorem sealing_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (nonce : CtxNonce) (sequence : U64) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) (((Records.sealing decode reserve ⟨.hidden nonce, sequence, context⟩).run past).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.1.2.length ≤ past.length + hits ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  rw [sealing_run] at reached
  by_cases admitted : context.associatedData.length = 151
  · simp only [dite_eq_left admitted, mem_support_bind_iff] at reached
    obtain ⟨head, sealed, continued⟩ := reached
    have first := raw_hidden_counts cfg world stop direction position implementation decode nonce
      (Records.rawSealContext sequence context admitted) context.plaintext before lower head sealed
    cases reply : head.1.1 with
    | none =>
        simp only [reply, support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact ⟨1, Nat.le_refl _, first.1, Nat.le_succ _, first.2⟩
    | some record =>
        simp only [reply] at continued
        have final := writer_counts cfg world stop direction position implementation reserve
          ⟨sequence, context.senderId, record.encode⟩ past head.1.2 head.2 result continued
        refine ⟨1, Nat.le_refl _, final.1.trans first.1, ?_, final.2.2.trans first.2⟩
        rw [final.2.1, List.length_append, List.length_singleton]
  · simp only [dite_eq_right admitted, support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact ⟨0, Nat.zero_le _, rfl, Nat.le_refl _, rfl⟩

/-- The actual frame-layer derivation keeps the same original frames and counted lower state while charging its KDF. -/
theorem frame_derive_run (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (lineage : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
      (countCtx implementation)) (((Records.frameDerive (lineage, .lineage index)).run past).run before)).run lower =
        pure (((((lineage, .lineage (index + 1)), slotAt cfg.setup.source world direction position lineage index), past),
          Records.chargeNative .kdf before), lower) := by
  rfl

/-- The literal send metadata wrapper adds no seal or frame; the internally derived hidden material supplies the same complete callback law. -/
theorem send_seal_counts (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT R ProbComp))
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (nonce : CtxNonce) (hidden : pending.material = .hidden nonce)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (lower : Nat × (R × Counts))
    (result : ((Option RawCtxSourceSend.Encrypted × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × (R × Counts)))
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith cfg world stop direction position
        (countCtx implementation)) (((Records.sendSeal decode reserve pending).run past).run before)).run lower)) :
    ∃ hits : Nat, hits ≤ 1 ∧ result.2.2.2 = (lower.2.2.1 + hits, lower.2.2.2) ∧
      result.1.1.2.length ≤ past.length + hits ∧
      result.1.2.1.1.server.world.world.produced = before.1.1.server.world.world.produced := by
  simp only [Records.sendSeal, StateT.run_map, simulateQ_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  rw [hidden] at called
  exact sealing_counts cfg world stop direction position implementation decode reserve nonce pending.sequence pending.context
    past before lower actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.known_counts' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.known_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.known_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_result]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.hidden_seal_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.hidden_seal_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.hidden_seal_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.known_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ambient_counts' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ambient_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ambient_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.known_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.cell_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.cell_step_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.cell_step_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotAt]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.derive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.derive_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.derive_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ctx_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ctx_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ctx_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_ctx]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.platform_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.platform_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.platform_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.ambient_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.record_hidden_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.record_hidden_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.record_hidden_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.hidden_seal_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.raw_hidden_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.raw_hidden_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.raw_hidden_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.record_hidden_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.writer_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.writer_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.writer_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.platform_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.sealing_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.sealing_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.sealing_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.raw_hidden_counts,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.writer_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.frame_derive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.frame_derive_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.frame_derive_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frameDerive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.send_seal_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.send_seal_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.send_seal_counts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCounting.sealing_counts]
