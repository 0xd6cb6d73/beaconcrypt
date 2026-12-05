-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeSource
/-! Authentication keeps the actual source World and every native suffix through its unchanged extracted controller, applying the native uniform mask only at its original final boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private def getWorld (before : StateB n source P KemSK) : PqxdhRecordLiftWorld.State n :=
  before.1.1.1.server.world.world.1

private def setWorld (before : StateB n source P KemSK) (after : PqxdhRecordLiftWorld.State n) : StateB n source P KemSK :=
  ((({before.1.1.1 with server := {before.1.1.1.server with world := {before.1.1.1.server.world with
    world := (after, before.1.1.1.server.world.world.2)}}}, before.1.1.2), before.1.2), before.2)

private theorem get_set_world (before : StateB n source P KemSK) (after : PqxdhRecordLiftWorld.State n) :
    getWorld (setWorld before after) = after := rfl

private theorem set_get_world (before : StateB n source P KemSK) : setWorld before (getWorld before) = before := rfl

private theorem set_set_world (before : StateB n source P KemSK) (middle after : PqxdhRecordLiftWorld.State n) :
    setWorld (setWorld before middle) after = setWorld before after := rfl

/-- The original bare World lens retains the complete native, provider, saved-receipt and root-cache suffix. -/
noncomputable def byteWorldWork {Value : Type} (work : StateT (PqxdhRecordLiftWorld.State n) ProbComp Value) :
    StateT (StateB n source P KemSK) ProbComp Value := fun before =>
  (fun result => (result.1, setWorld before result.2)) <$> work.run (getWorld before)

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem byte_world_pure {Value : Type} (value : Value) :
    (byteWorldWork (pure value) : StateT (StateB n source P KemSK) ProbComp Value) = pure value := by
  funext before
  simp only [byteWorldWork, StateT.run, pure_apply, map_pure, set_get_world]

private theorem byte_world_bind {A B : Type} (work : StateT (PqxdhRecordLiftWorld.State n) ProbComp A)
    (next : A → StateT (PqxdhRecordLiftWorld.State n) ProbComp B) :
    (byteWorldWork (work >>= next) : StateT (StateB n source P KemSK) ProbComp B) =
      byteWorldWork work >>= fun value => byteWorldWork (next value) := by
  funext before
  simp only [byteWorldWork, StateT.run, bind_apply, map_bind, bind_map_left,
    get_set_world, set_set_world]

private theorem byte_world_simulate {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) (work : OracleComp spec Value) :
    (byteWorldWork (simulateQ impl work) : StateT (StateB n source P KemSK) ProbComp Value) =
      simulateQ (fun query => byteWorldWork (impl query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact byte_world_pure value
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, byte_world_bind, ih]

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Actual source authentication callbacks run on the complete original byte World through its exact lens. -/
noncomputable def byteAuthenticationCallbacks : QueryImpl RegistrationAuthenticationExecutor.Spec
    (StateT (StateB n source P KemSK) ProbComp) := fun query =>
  byteWorldWork (RegistrationWorldAuthentication.implementation cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.route source.verify query)

/-- Every actual authentication callback retains the full source World, reply and Word suffix. -/
theorem authentication_callbacks_render (pinned : PqxdhSecretInputKdf.RootOutput)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((authenticationCallbacksH cfg.setup.source.crypto source.verify query).run before) =
      (byteAuthenticationCallbacks cfg query).run (projW cfg.setup.source pinned before) := by
  cases query with
  | hash request =>
      have compared := congrArg (fun work => Prod.map
        (fun digest => core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest)) id <$> work)
        (word_hash_render cfg.setup.source pinned (RegistrationInputs.hashBytes request) before)
      simp only [authenticationCallbacksH, bind_pure_comp, StateT.run, map_apply, cells,
        simulateQ_map, Functor.map_map, byteAuthenticationCallbacks, byteWorldWork,
        RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
        RegistrationWorldAuthentication.callbacks, simulateQ_spec_query, PqxdhRecordLiftWorld.handler,
        byteWorld, getWorld, setWorld, Prod.map_def, id_eq] at compared ⊢
      convert compared using 1
      rfl
  | mldsa request => rfl
  | ed25519 request => rfl

/-- The complete actual authentication controller preserves every source outcome and full World state before its final mask. -/
theorem authentication_program_render (pinned : PqxdhSecretInputKdf.RootOutput)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ (authenticationCallbacksH cfg.setup.source.crypto source.verify)
        (RegistrationAuthenticationExecutor.begin pin packet)).run before) =
      (byteWorldWork (RegistrationWorldAuthentication.begin cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.route source.verify pin packet)).run (projW cfg.setup.source pinned before) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  have compared := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    ((cells cfg pinned).mapStateTBase (authenticationCallbacksH cfg.setup.source.crypto source.verify))
    (byteAuthenticationCallbacks cfg) (projW cfg.setup.source pinned)
    (authentication_callbacks_render cfg pinned) (RegistrationAuthenticationExecutor.begin pin packet) before
  change _ = (simulateQ (fun query => byteWorldWork
    (RegistrationWorldAuthentication.implementation cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.route source.verify query)) (RegistrationAuthenticationExecutor.begin pin packet)).run
        (projW cfg.setup.source pinned before) at compared
  rw [← byte_world_simulate] at compared
  simpa only [RegistrationWorldAuthentication.begin, RegistrationWorldAuthentication.program,
    ← QueryImpl.simulateQ_compose, RegistrationWorldAuthentication.implementation] using compared

/-- The complete actual authentication callback applies its original final mask after all controller effects. -/
theorem authentication_masked_render (pinned : PqxdhSecretInputKdf.RootOutput)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before) =
      Prod.map id byteMask <$> (byteWorldWork (RegistrationWorldAuthentication.begin cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.route source.verify pin packet)).run (projW cfg.setup.source pinned before) := by
  have compared := congrArg (fun work => Prod.map id byteMask <$> work)
    (authentication_program_render cfg pinned pin packet before)
  simpa only [authenticateH, finishNativeH, StateT.run, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq, word_mask_render] using compared

/-- The actual original authentication source and platform packing give exactly the same final native mask. -/
theorem byte_authenticate_ambient (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateB n source P KemSK) :
    Prod.map id byteMask <$> (byteWorldWork (RegistrationWorldAuthentication.begin cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.route source.verify pin packet)).run before =
      (byteAmbient cfg (.inr (.authenticate pin packet))).run before := by
  simp only [byteWorldWork, getWorld, setWorld, byteMask, byteAmbient, ambientB,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformSourceAccept.authenticate,
    RegistrationNativePlatformMldsaProgram.lift_coins, StateT.run, map_apply, lift_apply,
    Functor.map_map, Prod.map_def, id_eq]

/-- The full actual authentication callback projects to its original native ambient source callback. -/
theorem ambient_authenticate_render (pinned : PqxdhSecretInputKdf.RootOutput)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before) =
      (byteAmbient cfg (.inr (.authenticate pin packet))).run (projW cfg.setup.source pinned before) :=
  (authentication_masked_render cfg pinned pin packet before).trans (byte_authenticate_ambient cfg pin packet _)

/-- The actual authentication callback matches the concrete pinned compiler branch, with all events, outcomes and state retained. -/
theorem authenticate_leaf_source (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
          cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
        (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
          (.inl (.inr (.authenticate pin packet)))).run (projW cfg.setup.source pinned before) :=
  (ambient_authenticate_render cfg pinned pin packet before).trans
    (byte_ambient_source cfg index pinned exposed (.inr (.authenticate pin packet)) _).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorldWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorldWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteAuthenticationCallbacks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteAuthenticationCallbacks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_callbacks_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_callbacks_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_program_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_program_render


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_masked_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_masked_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_authenticate_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_authenticate_ambient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_authenticate_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ambient_authenticate_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authenticate_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authenticate_leaf_source
