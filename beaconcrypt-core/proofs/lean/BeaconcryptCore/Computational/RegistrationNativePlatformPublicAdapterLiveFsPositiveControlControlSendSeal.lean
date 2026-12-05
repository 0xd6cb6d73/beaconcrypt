-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSendSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal
/-! Concrete ordinary sealing preserves the actual reached primitive/platform state while erasing only its extra attempted-frame journal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- Forgetting only the extra attempted-frame journal retains the original adaptive reply and complete primitive/platform poststates. -/
theorem native_backend_program_forget_frames {P KemSK E Reader Response I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value) (primitive : PqxdhRecordLiftWorld.Primitive)
    (previous : P) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    (fun actual => ((actual.1.1, actual.1.2), actual.2.1)) <$>
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) work).run primitive).run (previous, past) =
    ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run primitive).run previous := by
  rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source]
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using
    congrArg (fun program : OracleComp RawCtxMixedOwner.NativeSpec Value =>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) program).run primitive).run previous)
      (PqxdhDeploymentNative.logged_forget work past)

/-- Actual control seal queries use exactly the existing source AEAD/hash/writer service; the tagged KEM field is not queried or equated. -/
theorem control_send_seal_service {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformOrdinaryWorld.primitives
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame ∘ₛ
      RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift =
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.service controlHmac codec := by
  funext query
  rcases query with input | (bytes | frame) <;>
    simp only [QueryImpl.compose, RawCtxSourceSeal.sealLift, RawCtxMixedOwner.sendLift,
      simulateQ_spec_query]
  all_goals rfl

/-- The SAME logged control seal retains its complete primitive/platform result in the existing seal service after forgetting only the extra frame list. -/
theorem control_native_seal_forget_frames {Reader Response Value : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (work : OracleComp RawCtxSourceSeal.SealSpec Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    (fun actual => ((actual.1.1, actual.1.2), actual.2.1)) <$>
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
        codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame ∘ₛ
        RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift) work).run primitive).run (previous, past) =
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.service controlHmac codec) work).run primitive).run previous := by
  rw [← control_send_seal_service codec]
  simp only [QueryImpl.simulateQ_compose]
  exact native_backend_program_forget_frames
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
      (simulateQ RawCtxMixedOwner.sendLift (simulateQ RawCtxSourceSeal.sealLift work)) primitive previous past

/-- Every actual logged control seal outcome succeeds for the original admitted AD/body bounds, preserving its genuine reached states and frame list. -/
theorem control_native_seal_success {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSend.SealInput) (ad : input.context.associatedData.length = 151)
    (small : input.context.plaintext.length ≤ 20)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (actual : (Option Pqxdh.Bytes × PqxdhRecordLiftWorld.Primitive) ×
      (Unit × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames))
    (supported : actual ∈ support (((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
        codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame ∘ₛ
        RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)
      (RawCtxSourceSeal.sealInput input)).run primitive).run (previous, past))) :
    ∃ digest : CtxRomAuth.CtxDigest, actual.1.1 = some (CborTransport.render
      (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList)) := by
  have projected : ((actual.1.1, actual.1.2), actual.2.1) ∈ support
      (((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.service controlHmac codec)
        (RawCtxSourceSeal.sealInput input)).run primitive).run previous) := by
    rw [← control_native_seal_forget_frames codec _ primitive previous past, support_map]
    exact ⟨actual, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.seal_support
    controlHmac codec input ad small primitive previous _ projected

/-- Every actual entered control H seal succeeds under ANY chosen World from its original local AD/body bounds, retaining the full actual poststate. -/
theorem control_send_seal_world_success {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (ad : pending.context.associatedData.length = 151) (small : pending.context.plaintext.length ≤ 20)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (actual : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.Primitive) ×
      (Unit × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames))
    (supported : actual ∈ support (simulateQ (CellService.impl
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
      world stop + CellService.coins)
      (((sendLabelsH (cellH (P := Unit)) (nativeBackendH
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
        codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame) (.inr pending)).run primitive).run (previous, past)))) :
    ∃ digest : CtxRomAuth.CtxDigest, actual.1.1 = some (RawCtxSourceSend.encrypted
      ⟨pending.material, pending.sequence, pending.context⟩
      (CborTransport.render (RawCtxSourceSeal.frame
        ⟨pending.material, pending.sequence, pending.context⟩ pending.context.plaintext
        (List.replicate 16 0) digest.toList))) := by
  obtain ⟨native, member, same⟩ := send_seal_world_preimage
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
    world stop pending primitive (previous, past) actual supported
  obtain ⟨digest, returned⟩ := control_native_seal_success codec
    ⟨pending.material, pending.sequence, pending.context⟩ ad small primitive previous past native member
  exact ⟨digest, by simp only [same, returned, Option.map_some]⟩

/-- The actual entered seal has a supported successful full result for every chosen World and the original admitted local bounds; no successful-source witness is supplied. -/
theorem control_send_seal_world_supported {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext)
    (ad : pending.context.associatedData.length = 151) (small : pending.context.plaintext.length ≤ 20)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) :
    ∃ actual ∈ support (simulateQ (CellService.impl
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
      world stop + CellService.coins)
      (((sendLabelsH (cellH (P := Unit)) (nativeBackendH
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
        codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame) (.inr pending)).run primitive).run (previous, past))),
      ∃ digest : CtxRomAuth.CtxDigest, actual.1.1 = some (RawCtxSourceSend.encrypted
        ⟨pending.material, pending.sequence, pending.context⟩
        (CborTransport.render (RawCtxSourceSeal.frame
          ⟨pending.material, pending.sequence, pending.context⟩ pending.context.plaintext
          (List.replicate 16 0) digest.toList))) := by
  obtain ⟨actual, supported⟩ := OracleComp.support_nonempty (simulateQ (CellService.impl
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
    world stop + CellService.coins)
    (((sendLabelsH (cellH (P := Unit)) (nativeBackendH
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame) (.inr pending)).run primitive).run (previous, past)))
  exact ⟨actual, supported, control_send_seal_world_success codec world stop pending ad small primitive previous past actual supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_backend_program_forget_frames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_backend_program_forget_frames

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_send_seal_service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_send_seal_service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_native_seal_forget_frames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_native_seal_forget_frames

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_native_seal_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_native_seal_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_send_seal_world_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_send_seal_world_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_send_seal_world_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_send_seal_world_supported
