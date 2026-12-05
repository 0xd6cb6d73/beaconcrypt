-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
/-! Actual stored-AD Server routing consumes the complete selected-owner source law at the same assigned peer. Full peer-map publication, optional source replies, attempted writer frames and actual platform/cache state remain. A selected nonce stop is explicit and is not identified with formatting refusal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource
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

noncomputable def SendStops (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : ServerState Kernel Metadata PeerMetadata) (component : SourceState) : Prop :=
  match before.server.peers keyId with
  | none => False
  | some peer => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops
      prior parent target nonce next (sender before.server.metadata) (.inl plaintext)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associated keyId peer before.rawAttempts) component

/-- The actual assigned-peer source send uses its literal stored AD and selected owner, retaining the whole peer map, all attempted frames and dynamic platform/cache effects before the separate nonce stop. -/
theorem send_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : ServerState Kernel Metadata PeerMetadata)
    (decode : AdaptiveCtxReceive.RawDecoder) (previous : P) (component : SourceState)
    (clear : ¬ SendStops prior parent target nonce next associated sender plaintext keyId before component) :
    (fun result => ((result.1.1.1.map (Prod.map id (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key))), result.1.1.2),
      result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve
            prior parent target nonce next) associated sender plaintext keyId before).run).run []).run previous)).run component =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged (MldsaServerRouting.send associated sender plaintext keyId
            (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) before)))).run (previous, component.cache) := by
  cases found : before.server.peers keyId with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, found,
      OptionT.run_pure, StateT.run_pure, simulateQ_pure, map_pure,
      MldsaServerRouting.send, nativeServer, Option.map_none, PqxdhDeploymentNative.logged_pure]
    rfl
  | some peer =>
    have available : ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops
        prior parent target nonce next (sender before.server.metadata) (.inl plaintext)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associated keyId peer before.rawAttempts)
        component := by simpa only [SendStops, found] using clear
    let update := fun result : Option (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Unit) × Frames =>
      (result.1.map (fun actual => (actual.1,
        (⟨RawCtxServerRouting.putPeer (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) before).server
          keyId (nativePeer (RawCtxSelectedMessageReveals.nativeKernel key) peer) actual.2.owner.kernel,
            actual.2.rawAttempts⟩ : RawCtxServerRouting.State Metadata PeerMetadata))), result.2)
    have compiled := congrArg (fun work => (fun result => (update result.1, result.2)) <$> work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.send_source source reserve
        prior parent key target nonce next (sender before.server.metadata) (fun _ => none) plaintext
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associated keyId peer before.rawAttempts)
        previous component decode available)
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send,
      found, bind_pure_comp, OptionT.run_map, OptionT.run_mk,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation,
      StateT.run, map_apply, simulateQ_map, Functor.map_map,
      MldsaServerRouting.send, nativeServer, Option.map_some,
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource.send_source
