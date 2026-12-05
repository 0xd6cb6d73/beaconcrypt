-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsEvaluate
/-! Ordinary records reinstantiate the library chain step for each protocol direction. The same native KDF response and one-call primitive charge follow internally from the actual frame backend. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhSecretInputKdf (RootOutput)
variable {P : Type}

noncomputable def renderChain (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (chain : ChainH) :=
  CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle chain)

private theorem lineage_handler (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) :
    CellService.worldZero crypto root ∘ₛ lineageCells direction =
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl crypto
        ((CellService.ofRoot crypto root).start direction) [] 0 := by
  funext query
  cases query <;> rfl

/-- Every actual directional chain step returns exactly the native production response at world zero. -/
theorem chain_step_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (chain : ChainH) :
    Prod.map (fun next => CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle next)) id <$>
      simulateQ (CellService.worldZero crypto root) (chainStep chain) =
      pure (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response crypto.crypto
        (RawCtxChainSend.nativeRequest (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle chain))))) := by
  rcases chain with ⟨direction, handle⟩
  have checked := RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step_source crypto
    ((CellService.ofRoot crypto root).start direction) handle
  simpa only [chainStep, simulateQ_map, ← QueryImpl.simulateQ_compose, lineage_handler,
    Functor.map_map, Prod.map_def, id_eq, chainHandle, CellService.realize_ofLib, CellService.ofRoot] using checked



private theorem lift_step (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (chain : ChainH) :
    simulateQ (productionCell (P := P) crypto root) (chainStep chain) =
      StateT.lift (simulateQ (CellService.worldZero crypto root) (chainStep chain)) := by
  rcases chain with ⟨direction, handle⟩
  cases handle <;> apply StateT.ext <;> intro extra <;>
    simp [productionCell, chainStep, RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
      lineageCells, simulateQ_map, StateT.run_lift, bind_pure_comp, Functor.map_map]

theorem frame_kdf {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : RootOutput) (chain : ChainH) :
    RawCtxInterpretedReceive.decodeResponse <$>
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve
        (.inl (RawCtxChainSend.nativeRequest (renderChain setup.source root chain))) =
      (fun result => (renderChain setup.source root result.1, result.2)) <$>
        deriveH (productionCell setup.source root) chain := by
  rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.kdf_source]
  apply StateT.ext
  intro before
  simp only [StateT.run_map]
  change (fun result => (RawCtxInterpretedReceive.decodeResponse result.1, result.2)) <$>
      (pure (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest (renderChain setup.source root chain)),
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before) : StateT _ ProbComp _) =
    (fun result => ((renderChain setup.source root result.1.1, result.1.2), result.2)) <$>
      ((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)) <$>
        simulateQ (productionCell setup.source root) (chainStep chain))
  rw [lift_step]
  apply StateT.ext
  intro extra
  simp only [StateT.run_map, StateT.run_pure, StateT.run_lift, bind_pure_comp, Functor.map_map]
  have same := congrArg (Functor.map (fun result =>
    ((result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before), extra)))
    (chain_step_source setup.source root chain)
  simp only [Functor.map_map, Prod.map_def, id_eq, map_pure] at same
  exact same.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.renderChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.renderChain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.chain_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.chain_step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.frame_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.frame_kdf
