-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
/-! Literal raw Server routing retains malformed-header rejection, missing-peer rejection, every attempted receive and the entire stored-AD peer map. The current source receive has no added selected nonce stop and keeps the actual deployment frame journal and platform/shared-cache poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingReceiveSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RawCtxGenericRoleStorage RawCtxGenericServerNative
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
variable {P E Metadata PeerMetadata : Type}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT S m X) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before

/-- Every actual raw Server branch preserves its literal optional receive result, complete peer map, raw-attempt count and actual platform/cache state. -/
theorem source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (associated : PeerMetadata → Pqxdh.Bytes) (route : RawCtxServerRouting.SenderDecoder)
    (read : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (before : ServerState Kernel Metadata PeerMetadata)
    (previous : P) (component : SourceState) :
    (fun result => ((result.1.1.1.map (Prod.map id (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key))), result.1.1.2),
      result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve
            prior parent target nonce next) associated route read raw before).run).run []).run previous)).run component =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged (MldsaServerRouting.receive associated route read raw
            (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) before)))).run (previous, component.cache) := by
  cases routed : route raw with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed,
      OptionT.run_pure, StateT.run_pure, simulateQ_pure, map_pure,
      MldsaServerRouting.receive, nativeServer, PqxdhDeploymentNative.logged_pure]
    rfl
  | some keyId =>
    cases found : before.server.peers keyId with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, found,
        OptionT.run_pure, StateT.run_pure, simulateQ_pure, map_pure,
        MldsaServerRouting.receive, nativeServer, Option.map_none, PqxdhDeploymentNative.logged_pure]
      rfl
    | some peer =>
      let update := fun result : Option (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Unit) × Frames =>
        (result.1.map (fun actual => (actual.1,
          (⟨RawCtxServerRouting.putPeer (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) before).server
            keyId (nativePeer (RawCtxSelectedMessageReveals.nativeKernel key) peer) actual.2.owner.kernel,
              actual.2.rawAttempts⟩ : RawCtxServerRouting.State Metadata PeerMetadata))), result.2)
      have compiled := congrArg (fun work => (fun result => (update result.1, result.2)) <$> work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.raw_source source reserve
          prior parent key target nonce next (0#u64) read raw
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associated keyId peer before.rawAttempts)
          previous component)
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive,
        routed, found, bind_pure_comp, OptionT.run_map, OptionT.run_mk,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation,
        StateT.run, map_apply, simulateQ_map, Functor.map_map,
        MldsaServerRouting.receive, nativeServer, Option.map_some,
        PqxdhDeploymentNative.logged_map] at compiled ⊢
      convert compiled using 1
      all_goals congr 1
      all_goals funext result
      all_goals cases selected : result.1.1.1 with
      | none => rfl
      | some value =>
        have published := put_native (RawCtxSelectedMessageReveals.nativeKernel key) before keyId peer
          value.2.kernel value.2.rawAttempts
        simpa only [update, Option.map_some, Prod.map, RawCtxChainOwner.nativeState, id_eq] using
          congrArg (fun records => ((some (value.1, records), result.1.1.2), result.1.2, result.2.cache)) published

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingReceiveSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingReceiveSource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingReceiveSource.source
