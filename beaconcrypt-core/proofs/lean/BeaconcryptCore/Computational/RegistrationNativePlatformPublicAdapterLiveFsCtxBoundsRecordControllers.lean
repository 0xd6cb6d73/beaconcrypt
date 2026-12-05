-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsRecordLeaves
import BeaconcryptCore.Computational.RawCtxChainReceiveBounds

/-! Complete original receive/send controllers retain both opaque chains, every rollback/advancement branch and the complete frames/Word state. Their original syntax permits at most one opening or sealing callback; directional KDF calls contribute no CTX resource. No native source inverse or caller execution budget is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Exact complete-state reassociation lets an internally supplied all-state step bound compose through two changing state layers. -/
theorem nested_state_class_bound {ι κ X S T : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (p : spec.Domain → Prop) [DecidablePred p] (q : target.Domain → Prop) [DecidablePred q]
    (impl : QueryImpl spec (StateT S (StateT T (OracleComp target))))
    (work : OracleComp spec X) (count cost : Nat) (bounded : work.IsQueryBoundP p count)
    (steps : ∀ query first second, (((impl query).run first).run second).IsQueryBoundP q
      (if p query then cost else 0)) (first : S) (second : T) :
    (((simulateQ impl work).run first).run second).IsQueryBoundP q (count * cost) := by
  have flatSteps : ∀ query (before : S × T), ((impl.flattenStateT query).run before).IsQueryBoundP q
      (if p query then cost else 0) := by
    intro query before
    simpa only [QueryImpl.flattenStateT, StateT.mk, StateT.run, isQueryBoundP_map_iff] using steps query before.1 before.2
  have bound := state_class_bound p q impl.flattenStateT work count cost bounded flatSteps (first, second)
  simpa only [simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] using bound

/-- Every actual receive callback keeps its full states and charges only the optional opening class. -/
theorem record_receive_label_class (kind : QueryClass) (query : (Component.Records.ReceiveLabelSpec Slot).Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.receiveLabels query).run past).run before).IsQueryBoundP (servicePredicate kind)
      (if query.isRight = true then openingCost kind else 0) := by
  cases query with
  | inl chain => simpa only [Component.Records.receiveLabels, Sum.isRight_inl, Bool.false_eq_true, ite_false] using
      record_frame_derive_class kind chain past before
  | inr pending => simpa only [Component.Records.receiveLabels, Sum.isRight_inr, ite_true] using
      record_receive_open_class kind pending past before

/-- The complete original receive makes at most one actual opening even across all skipped-key and failure branches. -/
theorem record_receive_class (kind : QueryClass) (entry : Kernel) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.receive entry target context).run past).run before).IsQueryBoundP (servicePredicate kind)
      (openingCost kind) := by
  have sourceBound := RawCtxChainReceiveBounds.program_open_bound (Plaintext := RawCtxWholeOwner.Decrypted)
    (RawCtxChainReceive.normalBegin entry target context)
  have bound := nested_state_class_bound (fun query => query.isRight = true) (servicePredicate kind)
    Component.Records.receiveLabels _ 1 (openingCost kind) sourceBound (record_receive_label_class kind) past before
  simpa only [Component.Records.receive, RawCtxChainReceive.execute, Nat.one_mul] using bound

private theorem frame_state_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem sealing_worst_le (kind : QueryClass) (material : Slot) :
    sealingCost kind material ≤ (match kind with | .raw => 0 | _ => 1) := by
  cases kind <;> cases material <;> simp [sealingCost]

/-- Actual pending seals retain the SAME material and changed kernel/frame/Word, with zero raw-opening cost. -/
theorem record_send_seal_class {E : Type} (kind : QueryClass) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.sendSeal decode reserve pending).run past).run before).IsQueryBoundP (servicePredicate kind)
      (match kind with | .raw => 0 | _ => 1) := by
  have bound := record_sealing_class kind decode reserve ⟨pending.material, pending.sequence, pending.context⟩ past before
  have widened := bound.mono (sealing_worst_le kind pending.material)
  simpa only [Component.Records.sendSeal, StateT.run_map, frame_state_map_apply, StateT.run,
    isQueryBoundP_map_iff] using widened

/-- Every actual send callback keeps its real directional step or one pending seal/writer. -/
theorem record_send_label_class {E : Type} (kind : QueryClass) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (query : (Component.Records.SendLabelSpec Slot).Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.sendLabels decode reserve query).run past).run before).IsQueryBoundP (servicePredicate kind)
      (if query.isRight = true then (match kind with | .raw => 0 | _ => 1) else 0) := by
  cases query with
  | inl chain => simpa only [Component.Records.sendLabels, Sum.isRight_inl, Bool.false_eq_true, ite_false] using
      record_frame_derive_class kind chain past before
  | inr pending => simpa only [Component.Records.sendLabels, Sum.isRight_inr, ite_true] using
      record_send_seal_class kind decode reserve pending past before

/-- Complete original sends make at most one material seal, retaining advanced state even after an entered refusal. -/
theorem record_send_class {E : Type} (kind : QueryClass) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.send decode reserve entry context).run past).run before).IsQueryBoundP (servicePredicate kind)
      (match kind with | .raw => 0 | _ => 1) := by
  have sourceBound := RawCtxChainSend.program_seal_bound (Output := RawCtxSourceSend.Encrypted)
    (RawCtxChainSend.normalBegin entry context)
  have bound := nested_state_class_bound (fun query => query.isRight = true) (servicePredicate kind)
    (Component.Records.sendLabels decode reserve) _ 1 (match kind with | .raw => 0 | _ => 1)
    sourceBound (record_send_label_class kind decode reserve) past before
  simpa only [Component.Records.send, RawCtxChainSend.execute, Nat.one_mul] using bound

private theorem controller_rust_bind_ok {X Y : Type} {work : RustM X} {next : X → RustM Y} {value : Y}
    (returned : (work >>= next) = ok value) : ∃ result, work = ok result ∧ next result = ok value := by
  cases work with
  | ok result => exact ⟨result, rfl, returned⟩
  | fail error => cases returned
  | div => cases returned

private def sendContext : RawCtxChainSend.Start RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext → RawCtxSourceSend.SealContext
  | .exhausted _ context => context
  | .requested pending => pending.context

private theorem send_begin_context (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (result : RawCtxChainSend.Start RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (returned : RawCtxChainSend.beginSend entry context = ok result) : sendContext result = context := by
  unfold RawCtxChainSend.beginSend at returned
  obtain ⟨advanced, _advanced, returned⟩ := controller_rust_bind_ok returned
  cases sequence : advanced.sequence with
  | none => simp only [sequence] at returned; cases returned; rfl
  | some sequence =>
    simp only [sequence] at returned
    obtain ⟨original, _original, returned⟩ := controller_rust_bind_ok returned
    obtain ⟨equal, _equal, returned⟩ := controller_rust_bind_ok returned
    split at returned
    · obtain ⟨current, _current, returned⟩ := controller_rust_bind_ok returned
      split at returned <;> cases returned <;> rfl
    · cases returned; rfl

/-- The actual normalizer retains the supplied send context on every admitted or exhausted branch, independently of both chains and all private material. -/
theorem record_send_context (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    match RawCtxChainSend.normalBegin entry context with
    | .exhausted _ supplied => supplied = context
    | .requested pending => pending.context = context := by
  have same := send_begin_context entry context _ (RawCtxChainSend.normalBegin_exact entry context)
  cases found : RawCtxChainSend.normalBegin entry context <;> simpa only [found, sendContext] using same

/-- A local query-size property composes through both actual changing state layers, preserving the complete result tuple. Concrete controllers supply its syntax and step facts internally. -/
theorem nested_all_queries {ι κ X S T : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (impl : QueryImpl spec (StateT S (StateT T (OracleComp target))))
    (p : spec.Domain → Prop) (q : target.Domain → Prop) (work : OracleComp spec X)
    (bounded : work.AllQueriesSatisfy p)
    (steps : ∀ query first second, p query → (((impl query).run first).run second).AllQueriesSatisfy q)
    (first : S) (second : T) : (((simulateQ impl work).run first).run second).AllQueriesSatisfy q := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (steps query first second bounded.1)
      (fun result => ih result.1.1 (bounded.2 result.1.1) result.1.2 result.2)

/-- A pending send seals its SAME supplied context bytes; this local size condition comes from the original public/Fresh argument at concrete endpoints. -/
theorem record_send_seal_fits {E : Type} (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (maximum : Nat) (fits : pending.context.plaintext.length ≤ maximum)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.sendSeal decode reserve pending).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  simpa only [Component.Records.sendSeal, StateT.run_map, frame_state_map_apply, StateT.run,
    AllQueriesSatisfy, isQueryBound_map_iff] using
    record_sealing_fits decode reserve ⟨pending.material, pending.sequence, pending.context⟩ maximum fits past before

private def sendLabelFits (maximum : Nat) : (Component.Records.SendLabelSpec Slot).Domain → Prop
  | .inl _ => True
  | .inr pending => pending.context.plaintext.length ≤ maximum

private theorem send_label_fits {E : Type} (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (maximum : Nat)
    (query : (Component.Records.SendLabelSpec Slot).Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (fits : sendLabelFits maximum query) :
    (((Component.Records.sendLabels decode reserve query).run past).run before).AllQueriesSatisfy
      (fun request => servicePlaintextCost request ≤ maximum) := by
  cases query with
  | inl chain => exact no_seals_plaintext_fits _ maximum (record_frame_derive_class .seal chain past before)
  | inr pending => exact record_send_seal_fits decode reserve pending maximum fits past before

/-- Complete actual sends preserve the supplied plaintext-size fact through normal admission, directional advancement and every entered seal/writer result. -/
theorem record_send_fits {E : Type} (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (maximum : Nat) (fits : context.plaintext.length ≤ maximum)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.send decode reserve entry context).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  apply nested_all_queries (Component.Records.sendLabels decode reserve) (sendLabelFits maximum) _
    (RawCtxChainSend.execute entry context)
  · have retained := record_send_context entry context
    cases start : RawCtxChainSend.normalBegin entry context with
    | exhausted current supplied => simp [RawCtxChainSend.execute, start, RawCtxChainSend.program]
    | requested pending =>
      have same : pending.context = context := by simpa only [start] using retained
      simp only [RawCtxChainSend.execute, start, RawCtxChainSend.program, allQueriesSatisfy_query_bind_iff]
      refine ⟨trivial, fun reply => ?_⟩
      simp only [RawCtxChainSend.ready, AllQueriesSatisfy, sendLabelFits, same]
      exact ⟨fits, fun _ => trivial⟩
  · exact send_label_fits decode reserve maximum

/-- Complete actual receives submit no encryption plaintext, with no parser, phase or success condition. -/
theorem record_receive_fits (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (maximum : Nat) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) :
    (((Component.Records.receive entry target context).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) :=
  no_seals_plaintext_fits _ maximum (record_receive_class .seal entry target context past before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_state_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_state_class_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_label_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_label_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_seal_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_seal_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_label_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_label_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_all_queries' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_all_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_seal_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_seal_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_class includes [
  BeaconcryptCore.Computational.RawCtxChainReceiveBounds.program_open_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_state_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_class includes [
  BeaconcryptCore.Computational.RawCtxChainSend.program_seal_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_label_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_context,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_all_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_send_seal_fits]
