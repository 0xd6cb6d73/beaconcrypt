-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! Direction-indexed ordinary records use the same production cell evaluation and original native backend with complete primitive, platform and frame-journal state. This first transport changes only the oracle interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {P : Type}

noncomputable def productionCell (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) : QueryImpl CellSpec (StateT (P × Frames) ProbComp) :=
  fun query => StateT.lift (CellService.worldZero crypto root query)

theorem record_cell_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (query : CellSpec.Domain) (previous : P × Frames) :
    simulateQ (CellService.worldZero crypto root) ((cellH query).run previous) =
      ((productionCell crypto root query).run previous) := by
  change simulateQ (CellService.worldZero crypto root)
    ((fun reply => (reply, previous)) <$> CellSpec.query query) = _
  rw [simulateQ_map, simulateQ_spec_query]
  simp only [productionCell, StateT.run_lift, bind_pure_comp]

theorem derive_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (chain : ChainH)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero crypto root)
      (((deriveH cellH chain).run primitive).run previous) =
      (((deriveH (productionCell crypto root) chain).run primitive).run previous) := by
  unfold deriveH
  dsimp only [StateT.run]
  change simulateQ (CellService.worldZero crypto root)
    (((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)) <$>
      simulateQ cellH (chainStep chain)).run previous) =
    (((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)) <$>
      simulateQ (productionCell crypto root) (chainStep chain)).run previous)
  rw [StateT.run_map, StateT.run_map, simulateQ_map, QueryImpl.simulateQ_mapStateTBase_run]
  have same : (CellService.worldZero crypto root).mapStateTBase (cellH (P := P)) =
      productionCell crypto root := by
    funext query previous
    exact record_cell_source crypto root query previous
  rw [same]

variable {I KemSK E Reader Response Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
variable (root : PqxdhSecretInputKdf.RootOutput)

theorem native_backend_source (query : RawCtxMixedOwner.NativeSpec.Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      (((nativeBackendH setup codec reserve query).run primitive).run previous) =
      (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve query).run primitive).run previous) := by
  simp only [nativeBackendH, StateT.run]
  rw [← QueryImpl.simulateQ_compose]
  have same : CellService.worldZero setup.source root ∘ₛ
      (fun coin => (CellSpec.query (.inr coin) : OracleComp CellSpec _)) =
      QueryImpl.id' unifSpec := by
    funext coin
    simp [QueryImpl.compose, CellService.worldZero, CellService.coins, QueryImpl.id']
  rw [same, simulateQ_id']

theorem native_backend_program_source (work : OracleComp RawCtxMixedOwner.NativeSpec Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      (((simulateQ (nativeBackendH setup codec reserve) work).run primitive).run previous) =
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) work).run primitive).run previous) := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [native_backend_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.productionCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.productionCell
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_cell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_cell_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.derive_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.native_backend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.native_backend_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.native_backend_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.native_backend_program_source
