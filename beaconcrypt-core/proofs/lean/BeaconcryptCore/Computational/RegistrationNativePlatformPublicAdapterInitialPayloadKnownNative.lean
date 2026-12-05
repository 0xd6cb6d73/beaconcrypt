-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld
/-! Ordinary record primitives keep their actual known HKDF and AEAD computations while forwarding their public hashes to the selected component's common cache. The writer remains the current dynamic source writer, including its platform poststate. The executable compiler receives neither the component cache nor its selected key. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
variable {P E A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- Interpretation retains all component histories privately; only its actual common hash cache enters the source projection. -/
noncomputable def evaluate (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (work : StateT P (OracleComp Spec) A) : StateT (P × SourceState) ProbComp A := fun before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceImpl true decode crypto key) (work.run before.1)).run before.2

def project (before : P × SourceState) : P × CtxRO.QueryCache := (before.1, before.2.cache)

noncomputable def compile (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT P (OracleComp Spec))
  | .inr (.inr (.inr (.inr frame))) => fun before =>
      simulateQ PqxdhServerAuthCtxAmbient.coin ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before)
  | query => StateT.lift (PqxdhServerAuthCtxAmbient.native source (fun _ => none) query)

/-- Current source primitives without the separate native and uniform analysis counters. -/
noncomputable def source (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT (P × CtxRO.QueryCache) ProbComp)
  | .inr (.inr (.inr (.inr frame))) => fun before =>
      (fun written => (written.1, (written.2, before.2))) <$>
        (RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before.1
  | query => fun before =>
      (fun result => (result.1, (before.1, result.2.2))) <$>
        (RawCtxMixedShared.sharedImpl setup.crypto (fun _ => none) (RawCtxSourceHkdf.kdfImpl setup) query).run ((), before.2)

/-- The fixed decoder does not change a public hash request; its ordinary public-query history is recorded by the component. -/
theorem hash_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (bytes : Pqxdh.Bytes) (before : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) (PqxdhServerAuthCtxAmbient.hash bytes)).run before =
      (fun result => (result.1, { before with cache := result.2, selected := ({ before.selected.1 with publicInputs := bytes :: before.selected.1.publicInputs }, before.selected.2) })) <$>
        (ctxRandomOracle ((), bytes)).run before.cache := by
  simp [PqxdhServerAuthCtxAmbient.hash, sourceImpl, AdaptiveCtxSharedModes.localImpl,
    AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.hashImpl, StateT.run, map_apply]

noncomputable def interpreted (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT (P × SourceState) ProbComp) :=
  ((sourceImpl true decode crypto key).mapStateTBase (compile setup reserve)).flattenStateT

/-- Every ordinary callback preserves its exact optional reply, actual dynamic allocator poststate and common cache. -/
theorem query_source (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P × SourceState) :
    Prod.map id project <$> (interpreted setup.crypto key decode setup reserve query).run before =
      (source setup reserve query).run (project before) := by
  rcases query with request | (input | (input | (bytes | frame)))
  all_goals simp [interpreted, compile, source, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
    StateT.run, StateT.mk, StateT.lift, map_apply, PqxdhServerAuthCtxAmbient.native,
    PqxdhServerAuthCtxAmbient.hash, sourceImpl, AdaptiveCtxSharedModes.localImpl,
    AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.hashImpl,
    RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter, QueryImpl.compose,
    project, Prod.map]
  case inl => simp [RawCtxSharedPrimitive.nativeImpl, RawCtxSourceHkdf.kdfImpl, pure_apply]
  case inr.inl => simp only [pure_apply, map_pure]
  case inr.inr.inl =>
    simp only [RawCtxSharedPrimitive.nativeImpl, StateT.run, RawCtxSharedPrimitive.openingImpl, pure_apply, map_pure]
  case inr.inr.inr.inl =>
    simp only [RawCtxSharedPrimitive.nativeImpl]
    simp only [RawCtxSharedPrimitive.openingImpl, StateT.run, bind_pure_comp, Functor.map_map]
    rfl
  case inr.inr.inr.inr =>
    change (fun a => (a.1.1, a.1.2, a.2.cache)) <$>
      (simulateQ (sourceImpl true decode setup.crypto key)
        (simulateQ PqxdhServerAuthCtxAmbient.coin
          ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before.1))).run before.2 = _
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins]
    simp only [Functor.map_map]
    rfl

/-- Arbitrary adaptive native continuations retain the same source result, platform poststate and shared cache. -/
theorem program_source (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P × SourceState) :
    Prod.map id project <$> (simulateQ (interpreted setup.crypto key decode setup reserve) work).run before =
      (simulateQ (source setup reserve) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project (query_source setup key decode reserve) work before

/-- The saved executable program has the same full adaptive interpretation before source projection. -/
theorem compiled (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P × SourceState) :
    (simulateQ (interpreted setup.crypto key decode setup reserve) work).run before =
      (evaluate setup.crypto key decode (simulateQ (compile setup reserve) work)).run before := by
  unfold interpreted evaluate
  have actual := congrArg (fun computation => (fun result => (result.1.1, (result.1.2, result.2))) <$> computation)
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (sourceImpl true decode setup.crypto key) (compile setup reserve) work before.1 before.2)
  simpa only [Functor.map_map, Prod.mk.eta, StateT.run, id_map'] using actual.symm


/-- Counter projection is explicit and retains every actual writer/platform/cache effect of the current native source callback. -/
theorem ordinary_source {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => (result.1.1, (result.2, result.1.2.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve query).run before).run previous =
      (source setup.source reserve query).run (previous, before.2) := by
  have erased (query : RawCtxMixedOwner.NativeSpec.Domain) := congrArg
    (fun computation => (fun result => (result.1, (previous, result.2))) <$> computation)
    (PqxdhRecordLiftWorld.primitives_forget setup codec query before)
  simp only [Functor.map_map, Prod.map_def, id_eq] at erased
  rcases query with request | (input | (input | (bytes | frame)))
  case inr.inr.inr.inr =>
    rw [RegistrationNativePlatformOrdinaryWorld.writer_joint]
    simp only [source, StateT.run, Functor.map_map, RegistrationNativePlatformOrdinaryWorld.chargeWriter]
  all_goals
    simp only [RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, lift_apply, Functor.map_map]
  case inl => convert erased (.inl request) using 1 <;> rfl
  case inr.inl => convert erased (.inr (.inl input)) using 1 <;> rfl
  case inr.inr.inl => convert erased (.inr (.inr (.inl input))) using 1 <;> rfl
  case inr.inr.inr.inl => convert erased (.inr (.inr (.inr (.inl bytes)))) using 1 <;> rfl

noncomputable def ordinary {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT (P × PqxdhRecordLiftWorld.Primitive) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.2, result.1.2))) <$>
    ((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve query).run before.2).run before.1

def ordinaryProject (before : P × PqxdhRecordLiftWorld.Primitive) : P × CtxRO.QueryCache := (before.1, before.2.2)

/-- The same counter projection holds for the complete adaptive native record program, including every attempted frame writer. -/
theorem ordinary_program {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P × PqxdhRecordLiftWorld.Primitive) :
    Prod.map id ordinaryProject <$> (simulateQ (ordinary setup codec reserve) work).run before =
      (simulateQ (source setup.source reserve) work).run (ordinaryProject before) := by
  apply map_run_simulateQ_eq_of_query_map_eq _ _ ordinaryProject _ work before
  intro query previous
  simpa only [ordinary, ordinaryProject, StateT.run, Functor.map_map, Prod.map_def, id_eq] using
    ordinary_source setup codec reserve query previous.2 previous.1

/-- Flattening the actual primitive/platform stack preserves both mutable coordinates through every adaptive native query. -/
theorem ordinary_flatten {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P × PqxdhRecordLiftWorld.Primitive) :
    (simulateQ (ordinary setup codec reserve) work).run before =
      (fun result => (result.1.1, (result.2, result.1.2))) <$>
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run before.2).run before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [ordinary, StateT.run, bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨⟨reply, primitive⟩, previous⟩
    exact ih reply (previous, primitive)

/-- The literal current native program is the executable cache-free client, retaining its full reply and source platform/cache poststate. Only native/uniform analysis counters and added CTX bookkeeping are projected. -/
theorem actual_program {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (counts : PqxdhRecordLiftWorld.Counts)
    (previous : P) (before : SourceState) :
    (fun result => (result.1.1, (result.2, result.1.2.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run
        (counts, before.cache)).run previous =
      (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          ((simulateQ (compile setup.source reserve) work).run previous)).run before := by
  have operational := ordinary_program setup codec reserve work (previous, (counts, before.cache))
  rw [ordinary_flatten] at operational
  have component := program_source setup.source key decode reserve work (previous, before)
  rw [compiled] at component
  simpa only [evaluate, project, ordinaryProject, StateT.run, Functor.map_map, Prod.map_def, id_eq] using
    operational.trans component.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.actual_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.actual_program
