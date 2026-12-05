-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative
/-! Actual current callbacks without a KEM operation have an ordinary, pool-free interpretation. The proof retains all real source branches and current platform effects; only the already proved uniform analysis coordinate is normalized. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformViewStable (Stable)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec Current implementation current localService)
open RegistrationNativePlatformPublicAdapterArchivalKemNative (project)
open RegistrationNativeKemServerState (maskServer)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem server_source (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value)
    (same : Stable maskServer work) (before : Native) (previous : P) :
    (fun result => (result.1, (result.2, before.pool))) <$>
      (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformPublicAdapterArchivalKemInterface.server work)).run
          (RegistrationNativeKemServerState.project before, previous) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.server work)).run (before, previous) := by
  have changed := congrArg (fun computation =>
    (fun result => (result.1.1, ((RegistrationNativeKemServerState.mask
      { (RegistrationNativeKemServerState.ofNative before) with server := result.1.2 }, result.2), before.pool))) <$> computation)
    (congrFun (same before.server) previous)
  simpa only [RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, RegistrationNativePlatformExperiment.server,
    StateT.run, map_apply, Functor.map_map, project, RegistrationNativeKemServerState.project,
    RegistrationNativeKemServerState.ofNative, RegistrationNativeKemServerState.mask,
    maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq] using changed.symm

private theorem external_source (work : StateT P ProbComp Value) (before : Native) (previous : P) :
    (fun result => (result.1, (result.2, before.pool))) <$>
      (RegistrationNativePlatformPackedState.pack
        (StateT.lift work : StateT (RegistrationNativeKemServerState.State n source) (StateT P ProbComp) Value)).run
          (RegistrationNativeKemServerState.project before, previous) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (StateT.lift work : StateT Native (StateT P ProbComp) Value)).run (before, previous) := by
  simp only [RegistrationNativePlatformPackedState.pack, StateT.run, StateT.lift,
    bind_pure_comp, map_apply, Functor.map_map, project, Prod.map, id_eq]

variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

private theorem record_source (selected : PqxdhRecordLiftInterface.RecordQuery) (before : Native) (previous : P) :
    (fun result => (result.1, (result.2, before.pool))) <$>
      (RegistrationNativePlatformPackedState.pack
        (fun current => Prod.map id RegistrationNativeKemServerState.mask <$>
          (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route selected).run current)).run
          (RegistrationNativeKemServerState.project before, previous) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformOrdinaryExperiment.record setup wire reserveFrame route selected source)).run (before, previous) := by
  have changed := congrArg (Functor.map (fun result =>
    (result.1.1, ((RegistrationNativeKemServerState.ofNative result.1.2, result.2), result.1.2.pool))))
    (congrFun (RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input setup wire reserveFrame route selected before) previous)
  cases selected with
  | inl selected =>
      simpa only [RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformOrdinaryExperiment.record,
        RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryExperiment.world,
        RegistrationNativePlatformOrdinaryKemHandler.world, RegistrationNativePlatformOrdinaryExperiment.replaceWorld,
        RegistrationNativeKemCountedTrusted.withWorld, StateT.run, map_apply, Functor.map_map,
        RegistrationNativePlatformPublicAdapterArchivalNativeUniform.mask, project,
        RegistrationNativeKemServerState.toNative, RegistrationNativeKemServerState.ofNative,
        RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
        maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq] using changed.symm
  | inr selected =>
      rcases selected with ⟨owner, selected⟩
      cases selected <;> cases found : before.beacons[owner]? with
      | none =>
          simp only [RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformOrdinaryExperiment.record,
            RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, pure_apply, map_apply, map_pure,
            project,
            RegistrationNativeKemServerState.ofNative,
            RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
            maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq, found]
      | some selected =>
          simpa only [RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformOrdinaryExperiment.record,
        RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryExperiment.world,
        RegistrationNativePlatformOrdinaryKemHandler.world, RegistrationNativePlatformOrdinaryExperiment.replaceWorld,
        RegistrationNativeKemCountedTrusted.withWorld, StateT.run, map_apply, Functor.map_map,
        RegistrationNativePlatformPublicAdapterArchivalNativeUniform.mask, project,
        RegistrationNativeKemServerState.toNative, RegistrationNativeKemServerState.ofNative,
        RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
        maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq, found] using changed.symm


private theorem native_stable (work : StateT (RegistrationServerFrontendCompiler.State n) ProbComp Value)
    (same : RegistrationNativeKemCounterIndependence.Stable maskServer work) :
    Stable maskServer (RegistrationNativePlatformServerSdk.liftNative (m := StateT P ProbComp)
      RegistrationNativePlatformMldsaProgram.coins work) := by
  intro before
  funext previous
  simpa only [RegistrationNativePlatformServerSdk.liftNative, RegistrationNativePlatformMldsaProgram.lift_coins,
    StateT.run, StateT.lift, bind_pure_comp, map_apply, Functor.map_map, Prod.map, id_eq] using
    congrArg (fun computation => (fun result => (result, previous)) <$> computation) (same before)

variable [primitive : AdapterSealPrimitive.Operations]
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def native : QueryImpl (Current E) (StateT Native (StateT P ProbComp))
  | .pin => RegistrationNativePlatformExperiment.server
      (RegistrationNativePlatformSourceBuild.pin RegistrationNativePlatformMldsaProgram.coins)
  | .authenticate pin packet => RegistrationNativePlatformExperiment.server
      (RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformMldsaProgram.coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route source.verify pin packet)
  | .reserve => StateT.lift reserveRegistration
  | .retain accepted => RegistrationNativePlatformExperiment.server
      (RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
        (RegistrationServerNativeSource.retain created accepted))
  | .build handle application => RegistrationNativePlatformExperiment.server
      (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased
        reservePeer (RegistrationNativeMldsa.owned source credential) helper writer handle application)
  | .record selected => RegistrationNativePlatformOrdinaryExperiment.record setup wire reserveFrame route selected source
  | .writer selected => StateT.lift (writer selected)

/-- Each internally implemented current callback has the identical actual Native/platform result through the ordinary indexed KEM interface, with no caller simulation premise. -/
theorem query_source (checks : Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (selected : (Current E).Domain) (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (current selected)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (native setup wire route reserveFrame created credential view failure allocation reserveRegistration reservePeer erased helper writer selected)).run
          (before, previous) := by
  rw [project, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current_query]
  cases selected with
  | pin => exact server_source _ RegistrationNativePlatformPublicAdapterArchivalServerUniform.pin_input before previous
  | authenticate pin packet =>
      exact server_source _
        (RegistrationNativePlatformPublicAdapterArchivalServerUniform.authentication_input setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route source.verify pin packet)
        before previous
  | reserve => exact external_source _ before previous
  | retain accepted =>
      exact server_source _
        (native_stable _ (RegistrationNativeKemWorldAgreement.native_retain_input created accepted)) before previous
  | build handle application =>
      exact server_source _
        (RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.build_input setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
          (RegistrationNativeMldsa.owned source credential) helper writer handle application) before previous
  | record selected => exact record_source setup wire route reserveFrame selected before previous
  | writer selected => exact external_source _ before previous

/-- Any adaptive continuation of those actual pool-free callbacks retains its full current source/platform observation. -/
theorem program_source (checks : Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (work : OracleComp (Current E) Value) (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (simulateQ current work)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (simulateQ (native setup wire route reserveFrame created credential view failure allocation reserveRegistration reservePeer erased helper writer) work)).run
          (before, previous) := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (fun selected => RegistrationNativePlatformPackedState.pack
      (native setup wire route reserveFrame created credential view failure allocation reserveRegistration reservePeer erased helper writer selected))
    (fun selected => simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (current selected)) project
    (fun selected before => (query_source setup wire route reserveFrame created credential view failure allocation
      reserveRegistration reservePeer erased helper writer checks representation selected before.1 before.2).symm) work (before, previous)
  rw [← RegistrationNativePlatformPackedState.simulate_pack] at same
  rw [← QueryImpl.simulateQ_compose]
  exact same.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent.program_source
