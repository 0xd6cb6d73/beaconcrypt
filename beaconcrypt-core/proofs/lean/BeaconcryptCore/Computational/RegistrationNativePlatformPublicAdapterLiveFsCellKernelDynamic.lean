-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Opaque KDF handles retain the actual dynamic source KDF charge and arbitrary external platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle interpret)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep (step)
variable {Extra : Type}

/-- The executable operation uses only a cell service, never the protected lineage's bytes. -/
noncomputable def derive (cell : QueryImpl CellSpec (StateT Extra ProbComp)) (handle : Handle) :
    StateT PqxdhRecordLiftWorld.Primitive (StateT Extra ProbComp) (Handle × RatchetMaterial) := fun before =>
  (fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)) <$> simulateQ cell (step handle)

/-- World zero supplies production cells without touching the external platform or frame journal. -/
noncomputable def productionCells (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) : QueryImpl CellSpec (StateT Extra ProbComp) :=
  fun query => StateT.lift (lineageImpl source start [] 0 query)

private theorem lift_step (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (handle : Handle) :
    simulateQ (productionCells (Extra := Extra) source start) (step handle) =
      StateT.lift (simulateQ (lineageImpl source start [] 0) (step handle)) := by
  cases handle <;> apply StateT.ext <;> intro extra <;>
    simp [productionCells, step, simulateQ_map, StateT.run_lift, bind_pure_comp, Functor.map_map]

/-- Both handle cases preserve the actual KDF result, its one-call charge and the entire additional state. -/
theorem kdf (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT Extra ProbComp)))
    (actual : RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.KdfSource source backend) (handle : Handle) :
    RawCtxInterpretedReceive.decodeResponse <$> backend (.inl (RawCtxChainSend.nativeRequest (interpret source start [] handle))) =
      (fun result => (interpret source start [] result.1, result.2)) <$> derive (productionCells source start) handle := by
  rw [actual]
  apply StateT.ext
  intro before
  simp only [StateT.run_map]
  change (fun result => (RawCtxInterpretedReceive.decodeResponse result.1, result.2)) <$>
      (pure (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest (interpret source start [] handle)),
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before) : StateT Extra ProbComp _) =
    (fun result => ((interpret source start [] result.1.1, result.1.2), result.2)) <$>
      ((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)) <$>
        simulateQ (productionCells source start) (step handle))
  rw [lift_step]
  apply StateT.ext
  intro extra
  simp only [StateT.run_map, StateT.run_pure, StateT.run_lift, bind_pure_comp, Functor.map_map]
  have same := congrArg (Functor.map (fun result => ((result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before), extra)))
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step_source source start handle)
  simp only [Functor.map_map, Prod.map_def, id_eq, map_pure] at same
  exact same.symm

/-- The actual journal backend supplies the KDF equation; callers supply no source law. -/
theorem frame_kdf {I KemSK P E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput) (handle : Handle) :
    RawCtxInterpretedReceive.decodeResponse <$>
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve
        (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] handle))) =
      (fun result => (interpret setup.source start [] result.1, result.2)) <$>
        derive (productionCells setup.source start) handle :=
  kdf setup.source start (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.kdf_source setup codec reserve) handle

#guard_full_output_values kdf includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step_source]
#guard_full_output_values frame_kdf includes [kdf, RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.kdf_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.derive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.frame_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.frame_kdf
