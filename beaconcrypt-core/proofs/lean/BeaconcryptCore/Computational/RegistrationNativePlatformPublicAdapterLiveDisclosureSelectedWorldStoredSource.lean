-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingReceiveSource
/-! Both actual stored-AD Server record directions share the same private lookup, selected component, original frame logger and dynamic platform state. Only a reached nonempty selected send can add the explicit nonce stop; raw route failures and missing peers retain their original optional result and counter update. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RawCtxGenericRoleStorage
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
variable {P E Metadata PeerMetadata : Type}

noncomputable def Stops (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : ServerState Kernel Metadata PeerMetadata) (component : SourceState) : Prop :=
  match query with
  | .inl (plaintext, keyId) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource.SendStops
      prior parent target nonce next associated sender plaintext keyId before component
  | .inr _ => False

/-- The complete actual Server record handler retains every assigned peer, source reply, attempted writer frame and platform/cache poststate before the separately charged selected nonce stop. -/
theorem handler_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : ServerState Kernel Metadata PeerMetadata)
    (previous : P) (component : SourceState)
    (clear : ¬ Stops prior parent target nonce next associated sender query before component) :
    (fun result => ((result.1.1.1.map (Prod.map id (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key))), result.1.1.2),
      result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve
            prior parent target nonce next) associated sender route read query).run before).run).run []).run previous)).run component =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler associated sender route read query).run
            (nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) before)))).run (previous, component.cache) := by
  cases query with
  | inl input =>
    have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingSource.send_source source reserve
      prior parent key target nonce next associated sender input.1 input.2 before
      (RawCtxUniversalDecoder.decoder read) previous component clear
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      MldsaServerRouting.handler, StateT.run] at actual ⊢
    convert actual using 1 <;> congr 1
  | inr raw =>
    have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedStoredRoutingReceiveSource.source source reserve
      prior parent key target nonce next associated route read raw before previous component
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
      MldsaServerRouting.handler, StateT.run] at actual ⊢
    convert actual using 1 <;> congr 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource.handler_source
