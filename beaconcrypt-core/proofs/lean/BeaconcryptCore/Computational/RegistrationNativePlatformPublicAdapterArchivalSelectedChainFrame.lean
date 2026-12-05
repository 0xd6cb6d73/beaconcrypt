-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
/-! The exact dynamic native backend additionally retains the complete attempted-frame journal. Failed writer/reservation calls still record their reached frame; the original native counter/CTX state and platform poststate remain joint. The opaque-chain source equation is discharged from the literal backend's KDF branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame
open PqxdhServerAuthExperiment (Setup Codec)
variable {I KemSK P E Reader Response Value : Type} {base : OracleSpec I}
abbrev Frames := List RawCtxReceive.DecodedFrame

def note : RawCtxMixedOwner.NativeSpec.Domain → Frames → Frames
  | .inr (.inr (.inr (.inr frame))), past => past ++ [frame]
  | _, past => past

noncomputable def backend (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp)) :=
  fun query primitive previous => (fun result => ((result.1.1, result.1.2), (result.2, note query previous.2))) <$>
    ((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve query).run primitive).run previous.1

/-- The complete dynamic journal backend derives the narrow counted source KDF equation internally; no frame/allocator/native-law premise is supplied. -/
theorem kdf_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.KdfSource setup.source (backend setup codec reserve) := by
  intro chain
  funext primitive previous
  simp only [backend, StateT.run]
  have step := RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.platform_kdf setup codec reserve
    (RawCtxChainSend.nativeRequest chain) primitive previous.1
  simp only [StateT.run] at step
  rw [step, map_pure]
  rfl

private theorem frame_query (query : RawCtxMixedOwner.NativeSpec.Domain) (past : Frames) :
    (PqxdhDeploymentNative.frameLog query).run past =
      (fun reply => (reply, note query past)) <$> (RawCtxMixedOwner.NativeSpec.query query : OracleComp RawCtxMixedOwner.NativeSpec _) := by
  rcases query with request | (request | (request | (request | frame))) <;>
    simp only [PqxdhDeploymentNative.frameLog, note, StateT.run_lift, bind_pure_comp]
  rfl

/-- The fused private frame journal is the exact original source frameLog computation, preserving every native counter/cache and dynamic platform poststate. -/
theorem program_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (work : OracleComp RawCtxMixedOwner.NativeSpec Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) (past : Frames) :
    ((simulateQ (backend setup codec reserve) work).run primitive).run (previous, past) =
      (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          ((simulateQ PqxdhDeploymentNative.frameLog work).run past)).run primitive).run previous := by
  induction work using OracleComp.inductionOn generalizing primitive previous past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, frame_query,
      bind_map_left, map_bind]
    simp only [backend, StateT.run, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2 (note query past)

/-- The complete actual logged owner schedule is the opaque-chain schedule with the SAME original frame journal, native counter/CTX state and dynamic platform poststate; consumed input bytes are absent from the selected callbacks. -/
theorem logged_owner_source {Metadata Result : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RatchetChain) (sender : U64) (read : RawCtxReceive.FrameDecoder)
    (client : OracleComp RawCtxMixedOwner.SourceSpec Result)
    (state : RawCtxChainOwner.State RawCtxSelectedChain.Kernel Metadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((simulateQ (RawCtxMixedOwner.ownerImpl sender read) client).run
          (RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel target) state)))).run primitive).run previous =
      (fun result => (((result.1.1.1, RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel target) result.1.1.2),
          result.1.2), result.2)) <$>
        (((simulateQ (RawCtxChainOwner.ownerImpl
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.calls (backend setup codec reserve)
            (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target))) sender read) client).run state).run primitive).run (previous, []) := by
  have framed := program_source setup codec reserve
    ((simulateQ (RawCtxMixedOwner.ownerImpl sender read) client).run
      (RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel target) state)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_schedule setup.source (backend setup codec reserve)
      (kdf_source setup codec reserve) target sender read client state)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint

/-- The complete original stored-AD Server step preserves every peer, raw-attempt count, failed-writer frame and native/P effect under the dynamic opaque-chain interpreter. -/
theorem logged_server_source {Metadata PeerMetadata : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (state : RawCtxGenericRoleStorage.ServerState RawCtxSelectedChain.Kernel Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler associated sender route read query).run
          (RawCtxGenericRoleStorage.nativeServer (RawCtxSelectedChain.nativeKernel target) state)))).run primitive).run previous =
      (fun result => (((result.1.1.1, RawCtxGenericRoleStorage.nativeServer (RawCtxSelectedChain.nativeKernel target) result.1.1.2),
          result.1.2), result.2)) <$>
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
          (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.calls
            (backend setup codec reserve) (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target))))
          associated sender route read query).run state).run primitive).run (previous, [])) := by
  have framed := program_source setup codec reserve
    ((MldsaServerRouting.handler associated sender route read query).run
      (RawCtxGenericRoleStorage.nativeServer (RawCtxSelectedChain.nativeKernel target) state)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native
      (RawCtxSelectedChain.nativeKernel target) (backend setup codec reserve)
      (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.calls
        (backend setup codec reserve) (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target))))
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_step_source setup.source (backend setup codec reserve)
        (kdf_source setup codec reserve) target) associated sender route read query state)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.kdf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.kdf_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.logged_owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.logged_owner_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.logged_server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.logged_server_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame
