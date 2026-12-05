-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesRollback
/-! The literal actual Handle receive adapter uses complete primitive/platform/frame state. Its fixed-World interpretation is exactly the flattened stateful controller, retaining every reached callback effect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {P I KemSK E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- Exact full-state normalization uses the actual cell and native backend callbacks, not a supplied callback preservation law. -/
theorem actual_receive_run (world : CellService.World) (stop : Direction → Nat)
    (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive kernel target context).run primitive).run before) =
    (simulateQ ((CellService.impl setup.source world stop + CellService.coins).mapStateTBase
      (receiveLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve)).flattenStateT)
      (RawCtxChainReceive.execute kernel target context)).run (primitive, before) := by
  rw [← QueryImpl.simulateQ_mapStateTBase_run, OracleComp.simulateQ_flattenStateT_run]
  simp only [bind_pure_comp, simulateQ_map]
  rfl

/-- The actual full native Handle receive rolls back only its kernel on None in every fixed World and stop schedule. -/
theorem actual_receive_failure (world : CellService.World) (stop : Direction → Nat)
    (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames)
    (result : ((KernelH × core.option.Option RawCtxWholeOwner.Decrypted) × PqxdhRecordLiftWorld.Primitive) × (P × Frames))
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive kernel target context).run primitive).run before)))
    (failed : result.1.1.2 = .None) : result.1.1.1 = kernel := by
  have mapped : (result.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ ((CellService.impl setup.source world stop + CellService.coins).mapStateTBase
        (receiveLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve)).flattenStateT)
        (RawCtxChainReceive.execute kernel target context)).run (primitive, before)) := by
    rw [← actual_receive_run setup codec reserve world stop kernel target context primitive before, support_map]
    exact ⟨result, supported, rfl⟩
  exact execute_failure_entry _ kernel target context (primitive, before) _ mapped failed

/-- A failed actual receive retries the identical controller from the first attempt's reached primitive/platform/frame state. -/
theorem actual_retry_run (world : CellService.World) (stop : Direction → Nat)
    (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames)
    (result : ((KernelH × core.option.Option RawCtxWholeOwner.Decrypted) × PqxdhRecordLiftWorld.Primitive) × (P × Frames))
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive kernel target context).run primitive).run before)))
    (failed : result.1.1.2 = .None) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive result.1.1.1 target context).run result.1.2).run result.2) =
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive kernel target context).run result.1.2).run result.2) := by
  rw [actual_receive_failure setup codec reserve world stop kernel target context primitive before result supported failed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_receive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_receive_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_receive_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_receive_failure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_retry_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_retry_run
