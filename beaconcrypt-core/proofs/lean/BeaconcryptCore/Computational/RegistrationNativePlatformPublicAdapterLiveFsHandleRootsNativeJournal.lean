-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeSource
/-! The concrete original pinned Word compiler retains its native Get/Put masks and external platform boundary. Concrete journal updates preserve the source order without a premise about arbitrary native replacements. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- The original mode-specific Word service uses its actual compiler over the promoted pinned-root interpreter. -/
noncomputable def sourceWord := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
  (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
  (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)

/-- The concrete source compiler's ambient query is its original native callback with every private suffix retained. -/
theorem source_word_ambient
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Domain)
    (before : StateB n source P KemSK) :
    (sourceWord cfg index pinned exposed (.inl query)).run before = (byteAmbient cfg query).run before :=
  byte_ambient_source cfg index pinned exposed query before

/-- The source getter returns only its masked native client and retains the original external platform coordinate. -/
theorem source_get_run (before : StateB n source P KemSK) :
    (sourceWord cfg index pinned exposed (.inl (.inl .get))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1, byteMask before) := by
  rw [source_word_ambient]
  simp only [byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure, byteMask]

/-- The source setter stores the actual native mask while retaining platform, provider, receipts and root cache. -/
theorem source_put_run (after : RegistrationNativeKemServerState.State n source) (before : StateB n source P KemSK) :
    (sourceWord cfg index pinned exposed (.inl (.inl (.put after)))).run before =
      pure ((), (((RegistrationNativeKemServerState.mask after, before.1.1.2), before.1.2), before.2)) := by
  rw [source_word_ambient]
  simp only [byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

/-- Every actual source Get/Put modification keeps its original two mask boundaries and external platform state. -/
theorem source_modify_run (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source)
    (before : StateB n source P KemSK) :
    (simulateQ (sourceWord cfg index pinned exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change)).run before =
      pure ((), (((RegistrationNativeKemServerState.mask (change (RegistrationNativeKemServerState.mask before.1.1.1)),
        before.1.1.2), before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [source_get_run cfg index pinned exposed before]
  simp only [pure_bind]
  rw [source_put_run cfg index pinned exposed]
  rfl

/-- The actual handle getter projects its native-client reply and complete reached state to the original source getter. -/
theorem native_get_source (before : StateH n source P KemSK) :
    (fun result => ((renderNative cfg.setup.source pinned result.1).1,
      projW cfg.setup.source pinned result.2)) <$> simulateQ (cells cfg pinned) (getNativeH.run before) =
      (sourceWord cfg index pinned exposed (.inl (.inl .get))).run (projW cfg.setup.source pinned before) := by
  simp only [get_native_run, source_get_run, cells, simulateQ_pure, map_pure, projW, renderWord,
    render_maskNativeH, byteMask]

/-- The concrete actual request journal has the original source Get/Put masks and retains platform and all private state. -/
theorem server_request_source (request : RegistrationAgreementExecutor.Request) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverRequestH request).run before) =
      (simulateQ (sourceWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify fun state =>
          {state with server := {state.server with world := {state.server.world with
            requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded request}}})).run
          (projW cfg.setup.source pinned before) := by
  rw [source_modify_run]
  simp only [serverRequestH, StateT.run_bind, get_native_run, pure_bind, put_native_run, cells,
    simulateQ_pure, map_pure, projW, renderWord]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_word_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_word_ambient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_get_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_get_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_put_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_put_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_modify_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_modify_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_get_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_get_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_request_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_request_source
