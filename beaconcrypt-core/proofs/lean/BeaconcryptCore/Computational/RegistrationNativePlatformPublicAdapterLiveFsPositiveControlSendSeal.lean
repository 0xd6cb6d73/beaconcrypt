-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlStoredSend
/-! The actual opaque send sealing callback retains its original complete material, source context and ordered AEAD/CTX/writer effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The actual native seal adapter reads only SAME full material, allocated sequence and original authenticated context; neither opaque chain is reconstructed. -/
theorem send_seal_arguments
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext) :
    RawCtxSourceSend.arguments (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain)
        (fun _ => RawCtxSelectedChain.unusedChain) pending)) =
      ⟨pending.material, pending.sequence, pending.context⟩ := rfl

/-- The SAME actual H seal callback is the original ordered source sealing program with its actual optional reply and every base-state effect retained. -/
theorem send_labels_seal_program {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : QueryImpl (CellService.Spec + unifSpec) m)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext) :
    sendLabelsH cell backend (.inr pending) =
      (fun ciphertext => ciphertext.map (RawCtxSourceSend.encrypted
        ⟨pending.material, pending.sequence, pending.context⟩)) <$>
        simulateQ (backend ∘ₛ RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)
          (RawCtxSourceSeal.sealInput ⟨pending.material, pending.sequence, pending.context⟩) := by
  let input : RawCtxSourceSend.SealInput := ⟨pending.material, pending.sequence, pending.context⟩
  change simulateQ (backend ∘ₛ RawCtxMixedOwner.sendAdapter) (do
    let ciphertext ← RawCtxSourceSend.PrimitiveSpec.query (.inr input)
    pure (ciphertext.map (RawCtxSourceSend.encrypted input))) = _
  simp only [bind_pure_comp]
  change (fun ciphertext => ciphertext.map (RawCtxSourceSend.encrypted input)) <$>
    simulateQ backend (simulateQ RawCtxMixedOwner.sendLift
      (simulateQ RawCtxSourceSeal.sealLift (RawCtxSourceSeal.sealInput input))) = _
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]

/-- Every actual native callback uses only its original coins, so ANY chosen cell World retains its complete reply/primitive/platform/frame poststate exactly. -/
theorem native_backend_world_run {P KemSK E Reader Response I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((nativeBackendH setup codec reserve query).run primitive).run previous) =
      ((RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve query).run primitive).run previous := by
  exact coins_eval_world setup.source world stop _

/-- Full adaptive native execution retains SAME callback states and frame journal under ANY chosen World; this is direct coin interpretation, not a source-success inverse. -/
theorem native_backend_program_world_run {P KemSK E Reader Response I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value) (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((simulateQ (nativeBackendH setup codec reserve) work).run primitive).run previous) =
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) work).run primitive).run previous := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [native_backend_world_run]
    exact bind_congr fun actual => ih actual.1.1 actual.1.2 actual.2

/-- The actual entered H seal callback under ANY chosen World is the SAME original logged native seal program, retaining its complete primitive/cache/P/frame result and exact optional API reply. -/
theorem send_seal_world_run {P KemSK E Reader Response I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve) (.inr pending)).run primitive).run previous) =
      (fun actual => ((actual.1.1.map (RawCtxSourceSend.encrypted
        ⟨pending.material, pending.sequence, pending.context⟩), actual.1.2), actual.2)) <$>
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve ∘ₛ
          RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)
            (RawCtxSourceSeal.sealInput ⟨pending.material, pending.sequence, pending.context⟩)).run primitive).run previous := by
  rw [send_labels_seal_program]
  simp only [StateT.run_map, simulateQ_map]
  simp only [QueryImpl.simulateQ_compose]
  rw [native_backend_program_world_run]

/-- SAME original logged-native support supplies the actual entered H seal with its identical full poststate under ANY chosen World. -/
theorem send_seal_world_supported {P KemSK E Reader Response I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (native : (Option Pqxdh.Bytes × PqxdhRecordLiftWorld.Primitive) ×
      (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames))
    (supported : native ∈ support (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve ∘ₛ
          RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)
            (RawCtxSourceSeal.sealInput ⟨pending.material, pending.sequence, pending.context⟩)).run primitive).run previous)) :
    ((native.1.1.map (RawCtxSourceSend.encrypted ⟨pending.material, pending.sequence, pending.context⟩), native.1.2), native.2) ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve) (.inr pending)).run primitive).run previous)) := by
  rw [send_seal_world_run, support_map]
  exact Set.mem_image_of_mem _ supported

/-- Actual H seal support has a preimage in that SAME proved native computation, retaining complete Primitive/P/frame state and exact reply packing. -/
theorem send_seal_world_preimage {P KemSK E Reader Response I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (actual : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.Primitive) ×
      (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames))
    (supported : actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve) (.inr pending)).run primitive).run previous))) :
    ∃ native ∈ support (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve ∘ₛ
          RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)
            (RawCtxSourceSeal.sealInput ⟨pending.material, pending.sequence, pending.context⟩)).run primitive).run previous),
      actual = ((native.1.1.map (RawCtxSourceSend.encrypted ⟨pending.material, pending.sequence, pending.context⟩), native.1.2), native.2) := by
  rw [send_seal_world_run, support_map] at supported
  obtain ⟨native, member, same⟩ := supported
  exact ⟨native, member, same.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_arguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_arguments

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_labels_seal_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_labels_seal_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_backend_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_backend_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_backend_program_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_backend_program_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_world_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_world_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_world_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.send_seal_world_preimage
