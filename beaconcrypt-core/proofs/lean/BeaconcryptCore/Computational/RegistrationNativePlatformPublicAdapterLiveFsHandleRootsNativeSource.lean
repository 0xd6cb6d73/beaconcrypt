-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeLift
/-! The concrete original ambient compiler preserves its complete provider, saved root trace and pinned-root cache suffix on native callbacks. Original uniform sampling and native masks remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhCorrelatedExpand (rootCoins)

/-- The pinned interpreter forwards original uniform computations without touching its root cache or fresh count. -/
theorem pin_coins {Value : Type} (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)
    (work : ProbComp Value) (cache : RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (rootCoins work)).run cache =
      (fun value => (value, cache)) <$> work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
      change (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
        (PqxdhCorrelatedExpand.RootSpec.query (.inl query) >>= fun answer => rootCoins (next answer))).run cache = _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do
        let answer ← (unifSpec.query query : ProbComp _)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
          (rootCoins (next answer))).run cache) = _
      simp only [ih, map_bind]

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem pin_coins_apply {Value : Type} (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)
    (work : ProbComp Value) (cache : RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (rootCoins work) cache =
      (fun value => (value, cache)) <$> work := pin_coins index pinned work cache

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- The actual original byte ambient callback retains its private provider, permanent receipts and root cache. -/
noncomputable def byteAmbient
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Domain) :
    StateT (StateB n source P KemSK) ProbComp
      ((RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Range query) :=
  fun before => (fun result => (result.1, ((result.2, before.1.2), before.2))) <$>
    (ambientB cfg query).run before.1.1

/-- Masking the original bare World lens is exactly its original native ambient callback. -/
theorem byte_world_ambient (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : StateB n source P KemSK) :
    Prod.map id byteMask <$> (byteWorld query).run before =
      (byteAmbient cfg (.inl (.world query))).run before := by
  simp only [byteWorld, byteMask, byteAmbient, ambientB,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, Functor.map_map, Prod.map_def, id_eq]

/-- Every actual ambient branch of the original pinned Word compiler keeps its complete private suffix. -/
theorem byte_ambient_source (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Domain)
    (before : StateB n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
      (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (.inl query)).run before =
      (byteAmbient cfg query).run before := by
  rcases before with ⟨word, cache⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument,
    RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation,
    RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    StateT.run, simulateQ_map, map_apply, pin_coins_apply, Functor.map_map,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, byteAmbient]
  rfl

/-- The actual masked coin callback projects to the original byte ambient callback. -/
theorem ambient_coin_render (pinned : PqxdhSecretInputKdf.RootOutput) (coin : unifSpec.Domain)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((finishNativeH (worldWorkH (effectsH (.inl coin)))).run before) =
      (byteAmbient cfg (.inl (.world (.inl coin)))).run (projW cfg.setup.source pinned before) :=
  (masked_coin_render cfg.setup.source pinned coin before).trans (byte_world_ambient cfg _ _)

/-- The actual masked hash callback projects to the original byte ambient callback. -/
theorem ambient_hash_render (pinned : PqxdhSecretInputKdf.RootOutput) (bytes : Pqxdh.Bytes)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((finishNativeH (worldWorkH (effectsH (.inr (.hash bytes))))).run before) =
      (byteAmbient cfg (.inl (.world (.inr (.hash bytes))))).run (projW cfg.setup.source pinned before) :=
  (masked_hash_render cfg.setup.source pinned bytes before).trans (byte_world_ambient cfg _ _)

/-- The actual classical backend retains every operand and sampler and projects to its original native ambient callback. -/
theorem ambient_other_render (pinned : PqxdhSecretInputKdf.RootOutput)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((primitiveOtherH cfg.setup cfg.checks cfg.representation cfg.created.seed query).run before) =
      (byteAmbient cfg (.inl (.primitive query))).run (projW cfg.setup.source pinned before) := by
  have initial : (renderNative cfg.setup.source pinned before.1.1).1.server.world.auxiliary =
      before.1.1.server.world.auxiliary := rfl
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, cells, simulateQ_map,
    coins_eval, Functor.map_map, Prod.map_def, id_eq, projW, renderWord, render_maskNativeH,
    native_auxiliary_render, byteAmbient, ambientB,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, initial]

/-- The actual coin callback matches the concrete pinned compiler branch with every source suffix retained. -/
theorem coin_leaf_source (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (coin : unifSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((finishNativeH (worldWorkH (effectsH (.inl coin)))).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
          cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
        (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (.inl (.inl (.world (.inl coin))))).run
          (projW cfg.setup.source pinned before) :=
  (ambient_coin_render cfg pinned coin before).trans (byte_ambient_source cfg index pinned exposed (.inl (.world (.inl coin))) _).symm

/-- The actual hash callback matches the concrete pinned compiler branch with every source suffix retained. -/
theorem hash_leaf_source (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (bytes : Pqxdh.Bytes) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((finishNativeH (worldWorkH (effectsH (.inr (.hash bytes))))).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
          cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
        (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (.inl (.inl (.world (.inr (.hash bytes)))))).run
          (projW cfg.setup.source pinned before) :=
  (ambient_hash_render cfg pinned bytes before).trans (byte_ambient_source cfg index pinned exposed (.inl (.world (.inr (.hash bytes)))) _).symm

/-- The actual other callback matches the concrete pinned compiler branch with every source suffix retained. -/
theorem other_leaf_source (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((primitiveOtherH cfg.setup cfg.checks cfg.representation cfg.created.seed query).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
          cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
        (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (.inl (.inl (.primitive query)))).run
          (projW cfg.setup.source pinned before) :=
  (ambient_other_render cfg pinned query before).trans (byte_ambient_source cfg index pinned exposed (.inl (.primitive query)) _).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.pin_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.pin_coins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteAmbient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteAmbient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_world_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_world_ambient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_ambient_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_ambient_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_coin_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_coin_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_hash_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_hash_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_other_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_other_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.coin_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.coin_leaf_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.hash_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.hash_leaf_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.other_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.other_leaf_source
