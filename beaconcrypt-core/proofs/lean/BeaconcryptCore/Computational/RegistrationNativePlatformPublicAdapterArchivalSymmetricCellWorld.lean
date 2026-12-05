-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld
/-! Actual World initial-record and native KDF calls retain their exact original counter and request-kind updates when their reply is reified through the common full76 table. Ideal-cell sampling is separate bookkeeping and does not increment the original World uniform coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationWorldAgreement (State RecordCall)
open PqxdhJointKdf PqxdhJointKdfGame
open RawCtxKdfRequestTable (address initialAddress fullResponse initialResponse)
variable {n : Nat} {I KemSK Auxiliary Reader Response : Type} {base : OracleSpec I}

def chargePrimitive (before : PqxdhRecordLiftWorld.Primitive) : PqxdhRecordLiftWorld.Primitive :=
  ({before.1 with native := Function.update before.1.native .kdf (before.1.native .kdf + 1)}, before.2)

def chargeNative (before : State n Auxiliary) : State n Auxiliary :=
  {before with world := ({before.world.1 with primitive := chargePrimitive before.world.1.primitive}, before.world.2)}

def chargeRecord (kind : RecordCall) (before : State n Auxiliary) : State n Auxiliary :=
  {before with recordRequests := before.recordRequests ++ [kind]}

/-- The actual native KDF increments its original native counter once and preserves the entire other World, auxiliary and CTX state. -/
theorem native_kdf (setup : Setup base KemSK) (codec : Codec Reader Response)
    (request : ratchet.SymmetricRatchetKdfRequest) (before : State n Auxiliary) :
    (RegistrationWorldRecords.record setup codec (.inl request)).run before =
      pure (RawCtxSourceHkdf.response setup.source.crypto request, chargeNative before) := by
  rfl

/-- Actual initial64 evaluation records its original request kind and preserves every primitive counter, cache, owner and auxiliary field. -/
theorem initial_kdf (setup : Setup base KemSK) (codec : Codec Reader Response)
    (request : ratchet.InitialRatchetKdfRequest) (before : State n Auxiliary) :
    (RegistrationWorldRecords.handler setup codec (.initialKdf request)).run before =
      pure (core.option.Option.Some (RawCtxSourceHkdf.initialResponse setup.source.crypto request), chargeRecord .initialKdf before) := by
  rfl

/-- Actual typed ongoing KDF charges both its same native call and original typed request kind, while preserving the complete remaining World state. -/
theorem record_kdf (setup : Setup base KemSK) (codec : Codec Reader Response)
    (request : ratchet.SymmetricRatchetKdfRequest) (before : State n Auxiliary) :
    (RegistrationWorldRecords.handler setup codec (.ratchetKdf request)).run before =
      pure (core.option.Option.Some (RawCtxSourceHkdf.response setup.source.crypto request), chargeRecord .ratchetKdf (chargeNative before)) := by
  rfl

/-- The actual dynamic ordinary platform handler has the same one native KDF charge, literal reply and complete unchanged external P state; the real allocator/writer is not invoked on this leaf. -/
theorem platform_kdf {P E : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (request : ratchet.SymmetricRatchetKdfRequest) (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve (.inl request)).run before).run previous =
      pure ((RawCtxSourceHkdf.response setup.source.crypto request, chargePrimitive before), previous) := by
  rfl

inductive Frame where
  | record (kind : RecordCall)
  | nativeKdf

abbrev FrameSpec := Frame →ₒ Unit
abbrev Leaf := RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.Leaf
abbrev Other := Leaf + FrameSpec
abbrev Spec := Other + JointKdfRO

def frame : QueryImpl FrameSpec (StateT (State n Auxiliary) ProbComp)
  | .record kind => fun before => pure ((), chargeRecord kind before)
  | .nativeKdf => fun before => pure ((), chargeNative before)

noncomputable def leaf (setup : Setup base KemSK) (codec : Codec Reader Response) :
    QueryImpl Leaf (StateT (State n Auxiliary) ProbComp) :=
  RegistrationWorldRecords.handler (n := n) (Auxiliary := Auxiliary) setup codec +
    RegistrationWorldRecords.record (n := n) (Auxiliary := Auxiliary) setup codec

noncomputable def other (setup : Setup base KemSK) (codec : Codec Reader Response) :
    QueryImpl Other (StateT (State n Auxiliary) ProbComp) :=
  leaf (n := n) (Auxiliary := Auxiliary) setup codec + frame (n := n) (Auxiliary := Auxiliary)

noncomputable def compile : QueryImpl Leaf (OracleComp Spec) := by
  classical
  exact fun query => match query with
    | .inl (.initialKdf request) =>
        if request.info = ratchet.INITIAL_RATCHET_INFO then do
          let output ← Spec.query (.inr (initialAddress request))
          Spec.query (.inl (.inr (.record .initialKdf)))
          pure (.Some (initialResponse output))
        else Spec.query (.inl (.inl (.inl (.initialKdf request))))
    | .inl (.ratchetKdf request) => do
        Spec.query (.inl (.inr .nativeKdf))
        let output ← Spec.query (.inr (address request))
        Spec.query (.inl (.inr (.record .ratchetKdf)))
        pure (.Some (fullResponse output))
    | .inr (.inl request) => do
        Spec.query (.inl (.inr .nativeKdf))
        fullResponse <$> Spec.query (.inr (address request))
    | query => Spec.query (.inl (.inl query))

/-- Shared-cell reification retains the complete actual World's request-kind and native counters in addition to its source reply, auxiliary state and CTX cache. -/
theorem query_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : Leaf.Domain) (before : State n Auxiliary) :
    (simulateQ (RawCtxKdfRequestTable.directImpl setup.source (other setup codec)) (compile query)).run before =
      (leaf setup codec query).run before := by
  rcases query with recordQuery | nativeQuery
  · cases recordQuery with
    | initialKdf request =>
      by_cases canonical : request.info = ratchet.INITIAL_RATCHET_INFO
      · rcases request with ⟨input, info⟩
        simp only at canonical
        subst info
        simp only [compile, ite_true, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
          RawCtxKdfRequestTable.directImpl, other, QueryImpl.add_apply_inr, frame,
          StateT.run_bind, StateT.run_pure, pure_bind, RawCtxKdfRequestTable.initialResponse_source,
          leaf, QueryImpl.add_apply_inl]
        simp only [StateT.run, pure_bind]
        rfl
      · simp only [compile, canonical, ite_false, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl,
          other, QueryImpl.add_apply_inl]
    | ratchetKdf request =>
      simp only [compile, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
        RawCtxKdfRequestTable.directImpl, other, QueryImpl.add_apply_inr, frame,
        StateT.run_bind, StateT.run_pure, pure_bind, RawCtxKdfRequestTable.fullResponse_source,
        leaf, QueryImpl.add_apply_inl]
      simp only [StateT.run, pure_bind]
      rfl
    | _ => simp only [compile, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl, other, QueryImpl.add_apply_inl]
  · cases nativeQuery with
    | inl request =>
      simp only [compile, simulateQ_bind, simulateQ_spec_query, simulateQ_map,
        RawCtxKdfRequestTable.directImpl, other, QueryImpl.add_apply_inr, frame,
        StateT.run_bind, StateT.run_pure, map_pure, RawCtxKdfRequestTable.fullResponse_source,
        leaf]
      simp only [StateT.run, pure_bind]
      rfl
    | inr query => simp only [compile, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl, other, QueryImpl.add_apply_inl]

/-- Entire adaptive initial-record/native programs retain their full original World, all request/native/uniform counters, prior owner/seed history and shared CTX state under cell reification. -/
theorem program_source {Value : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (work : OracleComp Leaf Value) (before : State n Auxiliary) :
    (simulateQ (RawCtxKdfRequestTable.directImpl setup.source (other setup codec)) (simulateQ compile work)).run before =
      (simulateQ (leaf setup codec) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, query_source, ih]

/-- The actual whole counter-bearing World program shares one canonical full76 source table from empty initialization; private table erasure retains every original World coordinate. -/
theorem cold_table {Value : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (work : OracleComp Leaf Value) (before : State n Auxiliary) :
    (simulateQ (leaf setup codec) work).run before =
      (fun result => (result.1, result.2.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler (other setup codec)
          (RawCtxKdfRequestTable.memoImpl setup.source)) (simulateQ compile work)).run (before, ∅) := by
  have shared : RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler
      (other (n := n) (Auxiliary := Auxiliary) setup codec) (RawCtxKdfRequestTable.memoImpl setup.source) =
      RawCtxKdfRequestTable.tableImpl setup.source (other setup codec) := by
    funext query state
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler,
      RawCtxKdfRequestTable.tableImpl, StateT.run, bind_pure_comp]
  rw [shared, ← program_source setup codec work before]
  exact RawCtxKdfRequestTable.table_complete setup.source (other setup codec) (simulateQ compile work) before ∅
    (RawCtxKdfRequestTable.consistent_empty setup.source)

/-- Restoring the actual KDF/request counters never charges an ideal-cell draw to the original World uniform coordinate. -/
theorem frame_uniform (request : Frame) (before : State n Auxiliary)
    (result : Unit × State n Auxiliary) (supported : result ∈ support ((frame request).run before)) :
    result.2.world.1.primitive.1.uniform = before.world.1.primitive.1.uniform := by
  cases request <;> simp only [frame, StateT.run, mem_support_pure_iff] at supported
  all_goals cases supported
  all_goals rfl

/-- The shared ideal-cell sampler leaves the entire original World unchanged. Its76-byte miss draw is carried only by the separate table interpretation. -/
theorem cell_frame (setup : Setup base KemSK) (codec : Codec Reader Response)
    (request : JointKdfAddress) (before : State n Auxiliary) (cache : RawCtxKdfRequestTable.Table)
    (result : PqxdhFullSecretInputKdf.FullOutput × (State n Auxiliary × RawCtxKdfRequestTable.Table))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler (other setup codec)
      RawCtxSelectedParentTable.uniformMemo (.inr request)).run (before, cache))) : result.2.1 = before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler, StateT.run, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.native_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.native_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.initial_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.initial_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.record_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.record_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.platform_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.platform_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.cold_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.cold_table

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.frame_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.frame_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.cell_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.cell_frame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld
