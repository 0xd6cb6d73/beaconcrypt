-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
import BeaconcryptCore.Computational.MldsaServerRouting
/-! Opaque-kernel Server routing uses the actual stored authenticated peer metadata for associated data. It never recomputes AD from identities. Original sender selection, routing, absent-peer replies, raw-attempt increments and full-map publication are retained, and native transport consumes proved per-owner operational equations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
open RawCtxGenericRoleStorage (Peer ServerState nativeServer)
variable {Kernel Metadata PeerMetadata A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

abbrev OwnerOperation (Kernel : Type) (m : Type → Type) :=
  (sender : U64) → (decode : RawCtxReceive.FrameDecoder) →
    QueryImpl RawCtxMixedOwner.SourceSpec (StateT (RawCtxChainOwner.State Kernel Unit) m)

def selected (associatedData : PeerMetadata → Pqxdh.Bytes) (keyId : U64)
    (peer : Peer Kernel PeerMetadata) (attempts : Nat) : RawCtxChainOwner.State Kernel Unit :=
  ⟨peer.kernel, keyId, associatedData peer.metadata, (), attempts⟩

noncomputable def send (operation : OwnerOperation Kernel m) (associatedData : PeerMetadata → Pqxdh.Bytes)
    (sender : Metadata → U64) (plaintext : Pqxdh.Bytes) (keyId : U64) (state : ServerState Kernel Metadata PeerMetadata) :
    m (Option RawCtxSourceSend.Encrypted × ServerState Kernel Metadata PeerMetadata) :=
  match state.server.peers keyId with
  | none => pure (none, state)
  | some peer => do
      let result ← (operation (sender state.server.metadata) (fun _ => none) (.inl plaintext)).run
        (selected associatedData keyId peer state.rawAttempts)
      pure (result.1, ⟨RawCtxGenericServer.putPeer state.server keyId peer result.2.kernel, result.2.rawAttempts⟩)

noncomputable def receive (operation : OwnerOperation Kernel m) (associatedData : PeerMetadata → Pqxdh.Bytes)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (state : ServerState Kernel Metadata PeerMetadata) :
    m (core.option.Option RawCtxWholeOwner.Decrypted × ServerState Kernel Metadata PeerMetadata) :=
  match route raw with
  | none => pure (.None, {state with rawAttempts := state.rawAttempts + 1})
  | some keyId => match state.server.peers keyId with
    | none => pure (.None, {state with rawAttempts := state.rawAttempts + 1})
    | some peer => do
        let result ← (operation (0#u64) decode (.inr raw)).run (selected associatedData keyId peer state.rawAttempts)
        pure (result.1, ⟨RawCtxGenericServer.putPeer state.server keyId peer result.2.kernel, result.2.rawAttempts⟩)

noncomputable def handler (operation : OwnerOperation Kernel m) (associatedData : PeerMetadata → Pqxdh.Bytes)
    (sender : Metadata → U64) (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxServerMixed.SourceSpec (StateT (ServerState Kernel Metadata PeerMetadata) m) := fun query state =>
  match query with
  | .inl (plaintext, keyId) => send operation associatedData sender plaintext keyId state
  | .inr raw => receive operation associatedData route decode raw state

/-- Mutable owner selection uses the same stored authenticated AD and preserves the exact native attempted-receive count. -/
theorem selected_native (interpret : Kernel → ConcreteRatchetKernel) (associatedData : PeerMetadata → Pqxdh.Bytes)
    (keyId : U64) (peer : Peer Kernel PeerMetadata) (attempts : Nat) :
    RawCtxChainOwner.nativeState interpret (selected associatedData keyId peer attempts) =
      ⟨MldsaServerRouting.selected associatedData keyId (RawCtxGenericServerNative.nativePeer interpret peer), attempts⟩ := rfl

variable (interpret : Kernel → ConcreteRatchetKernel) (primitive : QueryImpl RawCtxMixedOwner.NativeSpec m)
    (operation : OwnerOperation Kernel m)
    (realized : ∀ sender decode query (before : RawCtxChainOwner.State Kernel Unit),
      simulateQ primitive ((RawCtxMixedOwner.ownerImpl sender decode query).run (RawCtxChainOwner.nativeState interpret before)) =
        Prod.map id (RawCtxChainOwner.nativeState interpret) <$> (operation sender decode query).run before)

include realized

/-- The actual stored-AD source send retains the entire assigned-peer map and every primitive poststate under opaque interpretation. -/
theorem send_native (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (state : ServerState Kernel Metadata PeerMetadata) :
    simulateQ primitive (MldsaServerRouting.send associatedData sender plaintext keyId (nativeServer interpret state)) =
      Prod.map id (nativeServer interpret) <$> send operation associatedData sender plaintext keyId state := by
  cases found : state.server.peers keyId with
  | none => simp [MldsaServerRouting.send, send, nativeServer, found, Prod.map_def]
  | some peer =>
    simp only [MldsaServerRouting.send, send, nativeServer, found, Option.map_some,
      bind_pure_comp, simulateQ_map]
    have owner := realized (sender state.server.metadata) (fun _ => none) (.inl plaintext)
      (selected associatedData keyId peer state.rawAttempts)
    rw [selected_native] at owner
    simp only [StateT.run, RawCtxGenericServerNative.nativePeer] at owner
    rw [owner]
    simp only [Functor.map_map]
    congr 1
    funext result
    exact congrArg (Prod.mk result.1)
      (RawCtxGenericServerNative.put_native interpret state keyId peer result.2.kernel result.2.rawAttempts).symm

/-- Failed routing, absent peers and every actual raw owner reply preserve stored AD, all raw attempts and the entire source map. -/
theorem receive_native (associatedData : PeerMetadata → Pqxdh.Bytes) (route : RawCtxServerRouting.SenderDecoder)
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (state : ServerState Kernel Metadata PeerMetadata) :
    simulateQ primitive (MldsaServerRouting.receive associatedData route decode raw (nativeServer interpret state)) =
      Prod.map id (nativeServer interpret) <$> receive operation associatedData route decode raw state := by
  cases routed : route raw with
  | none => simp [MldsaServerRouting.receive, receive, nativeServer, routed, Prod.map_def]
  | some keyId =>
    cases found : state.server.peers keyId with
    | none => simp [MldsaServerRouting.receive, receive, nativeServer, routed, found, Prod.map_def]
    | some peer =>
      simp only [MldsaServerRouting.receive, receive, nativeServer, routed, found, Option.map_some,
        bind_pure_comp, simulateQ_map]
      have owner := realized (0#u64) decode (.inr raw) (selected associatedData keyId peer state.rawAttempts)
      rw [selected_native] at owner
      simp only [StateT.run, RawCtxGenericServerNative.nativePeer] at owner
      rw [owner]
      simp only [Functor.map_map]
      congr 1
      funext result
      exact congrArg (Prod.mk result.1)
        (RawCtxGenericServerNative.put_native interpret state keyId peer result.2.kernel result.2.rawAttempts).symm

/-- Both actual source directions use the original stored-AD route, with no AD reconstruction or peer-identity injectivity premise. -/
theorem handler_native (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (state : ServerState Kernel Metadata PeerMetadata) :
    simulateQ primitive ((MldsaServerRouting.handler associatedData sender route decode query).run (nativeServer interpret state)) =
      Prod.map id (nativeServer interpret) <$> ((handler operation associatedData sender route decode query).run state) := by
  cases query with
  | inl input => exact send_native interpret primitive operation realized associatedData sender input.1 input.2 state
  | inr raw => exact receive_native interpret primitive operation realized associatedData route decode raw state

/-- Every adaptive stored-AD Server source program keeps its complete mutable peer map and actual source primitive effects. -/
theorem program_native (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxServerMixed.SourceSpec A) (state : ServerState Kernel Metadata PeerMetadata) :
    simulateQ primitive ((simulateQ (MldsaServerRouting.handler associatedData sender route decode) work).run (nativeServer interpret state)) =
      Prod.map id (nativeServer interpret) <$> ((simulateQ (handler operation associatedData sender route decode) work).run state) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  apply Eq.symm
  apply map_run_simulateQ_eq_of_query_map_eq _ _ (nativeServer interpret) _ work state
  intro query before
  exact (handler_native interpret primitive operation realized associatedData sender route decode query before).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.program_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.program_native
