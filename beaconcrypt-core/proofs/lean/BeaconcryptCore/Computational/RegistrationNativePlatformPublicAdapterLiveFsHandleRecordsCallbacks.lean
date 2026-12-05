-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsEvaluate
/-! Every adaptive send and receive callback preserves the complete production evaluation with its primitive, platform and frame journal. The generic controller keeps its original look-ahead and rollback control flow. -/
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
/-- Each receive subcall interprets the same opaque KDF or exact native opening callback. -/
theorem receiveLabels_source {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (query : (RawCtxChainReceive.ReceiveSpec ChainH
      ChainH RatchetMaterial
      RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      (((receiveLabelsH cellH
        (nativeBackendH setup codec reserve) query).run primitive).run previous) =
    (((receiveLabelsH
       (productionCell setup.source root)
       (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) query).run primitive).run previous) := by
  cases query with
  | inl handle => exact derive_source setup.source root handle primitive previous
  | inr pending =>
    simp [receiveLabelsH,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative,
      QueryImpl.compose, native_backend_program_source]

/-- Each send subcall interprets the same opaque KDF or exact native sealing callback. -/
theorem sendLabels_source {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (query : (RawCtxChainSend.SendSpec ChainH
      ChainH RatchetMaterial
      RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      (((sendLabelsH cellH
        (nativeBackendH setup codec reserve) query).run primitive).run previous) =
    (((sendLabelsH
       (productionCell setup.source root)
       (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) query).run primitive).run previous) := by
  cases query with
  | inl handle => exact derive_source setup.source root handle primitive previous
  | inr pending =>
    simp [sendLabelsH,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative,
      QueryImpl.compose, native_backend_program_source]

/-- The complete adaptive receive continuation preserves both actual backend state layers. -/
theorem receiveProgram_source {I KemSK E Reader Response Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp (RawCtxChainReceive.ReceiveSpec ChainH
      ChainH RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted) Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      (((simulateQ (receiveLabelsH cellH
        (nativeBackendH setup codec reserve)) work).run primitive).run previous) =
    (((simulateQ (receiveLabelsH
      (productionCell setup.source root)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work).run primitive).run previous) := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [receiveLabels_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

/-- The complete adaptive send continuation preserves both actual backend state layers. -/
theorem sendProgram_source {I KemSK E Reader Response Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp (RawCtxChainSend.SendSpec ChainH
      ChainH RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      (((simulateQ (sendLabelsH cellH
        (nativeBackendH setup codec reserve)) work).run primitive).run previous) =
    (((simulateQ (sendLabelsH
      (productionCell setup.source root)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work).run primitive).run previous) := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [sendLabels_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receiveLabels_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receiveLabels_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sendLabels_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sendLabels_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receiveProgram_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receiveProgram_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sendProgram_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sendProgram_source
