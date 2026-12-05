-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic
/-! The opaque chain interpreter preserves arbitrary extra stateful effects in its native backend. Its narrow local KDF equation is discharged by actual counted dynamic source backends, including a separate frame journal; no complete callback correspondence or security premise is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric
open RawCtxSelectedChain (Slot Kernel interpret nativeKernel)
open RawCtxChainInterpretation RawCtxMaterialInterpretation
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative derive receiveLabels sendLabels calls receive_open send_seal)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

def KdfSource (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m)) : Prop :=
  ∀ chain : RatchetChain, backend (.inl (RawCtxChainSend.nativeRequest chain)) = fun before =>
    pure (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest chain),
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)

/-- A local counted-KDF source equation suffices for the exact hidden/known step law, with every extra monadic effect retained. -/
theorem receive_kdf (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (kdf : KdfSource source backend) (target : RatchetChain) (slot : Slot) :
    RawCtxInterpretedReceive.decodeResponse <$> receiveNative backend (.inl (RawCtxChainSend.nativeRequest (interpret target slot))) =
      (fun reply => (interpret target reply.1, reply.2)) <$>
        receiveLabels backend (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)) (.inl slot) := by
  simp only [receiveNative, QueryImpl.compose, RawCtxWholeOwner.adapter,
    RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter, RawCtxMixedOwner.receiveLift, OracleSpec.query, simulateQ_query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map]
  cases slot with
  | hidden =>
    change RawCtxInterpretedReceive.decodeResponse <$> backend (.inl (RawCtxChainSend.nativeRequest target)) = _
    rw [kdf target]
    funext before
    simp only [receiveLabels, derive, map_apply, map_pure, interpret, Prod.map, id_eq]
  | known chain =>
    simp only [receiveLabels, derive, interpret, Functor.map_map]

/-- The same KDF equation serves both actual source directions without revealing the consumed chain. -/
theorem send_kdf (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (kdf : KdfSource source backend) (target : RatchetChain) (slot : Slot) :
    RawCtxInterpretedReceive.decodeResponse <$> sendNative backend (.inl (RawCtxChainSend.nativeRequest (interpret target slot))) =
      (fun reply => (interpret target reply.1, reply.2)) <$>
        sendLabels backend (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)) (.inl slot) :=
  receive_kdf source backend kdf target slot

/-- The complete source send law retains arbitrary additional backend effects, including dynamic frame journals. -/
theorem send_source (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (kdf : KdfSource source backend)
    (target : RatchetChain) (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendNative backend)
      (RawCtxSourceSend.send (nativeKernel target entry) context) =
      (fun result => (nativeKernel target result.1, result.2)) <$>
        simulateQ (sendLabels backend
          (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)))
          (RawCtxChainSend.execute entry context) := by
  rw [nativeKernel, RawCtxInterpretedSend.send_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainSend.execute_native (interpret target) (interpret target)
    (sendLabels backend
      (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)))
    (sendNative backend ∘ₛ RawCtxInterpretedSend.nativeAdapter)
    ?_ ?_ entry context
  · rw [mapped, Functor.map_map]
    rfl
  · exact fun request => (simulateQ_map (sendNative backend)
      ((RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret target request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (sendNative backend)
            (.inl (RawCtxChainSend.nativeRequest (interpret target request))))).trans (send_kdf source backend kdf target request))
  · exact fun pending => (simulateQ_spec_query (sendNative backend) _).trans
      (send_seal _ target _ pending)

/-- Every actual dynamic receive keeps its skipped derivations, optional opening, rollback and full native/P effects while carrying an opaque consumed-chain slot. -/
theorem receive_source (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (kdf : KdfSource source backend)
    (target : RatchetChain) (entry : Kernel) (requested : U64) (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveNative backend)
      (RawCtxOwnerOracle.receive (nativeKernel target entry) requested context) =
      (fun result => (nativeKernel target result.1, result.2)) <$>
        simulateQ (receiveLabels backend
          (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)))
          (RawCtxChainReceive.execute entry requested context) := by
  rw [nativeKernel, RawCtxInterpretedReceive.receive_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainReceive.execute_native (interpret target) (interpret target)
    (receiveLabels backend
      (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)))
    (receiveNative backend ∘ₛ RawCtxInterpretedReceive.nativeAdapter)
    ?_ ?_ entry requested context
  · simpa only [Functor.map_map, nativeKernel] using congrArg
      (fun work => (fun result => (ConcreteRatchetKernel.mk result.1, result.2)) <$> work) mapped
  · exact fun request => (simulateQ_map (receiveNative backend)
      ((RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret target request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (receiveNative backend)
            (.inl (RawCtxChainSend.nativeRequest (interpret target request))))).trans (receive_kdf source backend kdf target request))
  · exact fun pending => (simulateQ_spec_query (receiveNative backend) _).trans
      (receive_open _ target _ pending)

/-- One complete original send/raw owner callback preserves its optional reply, raw-attempt metadata and all counted dynamic backend/P effects under opaque-chain interpretation. -/
theorem owner_step_source {Metadata : Type} (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (kdf : KdfSource source backend)
    (target : RatchetChain) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (state : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ backend
      ((RawCtxMixedOwner.ownerImpl senderId decode query).run (RawCtxChainOwner.nativeState (nativeKernel target) state)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel target)) <$>
        (RawCtxChainOwner.ownerImpl (calls backend
          (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target))) senderId decode query).run state :=
  RawCtxChainOwner.owner_native (nativeKernel target)
    (calls backend
      (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target)))
    backend
    (receive_source source backend kdf target) (send_source source backend kdf target) senderId decode query state

/-- Arbitrary adaptive actual send/raw owner work retains the complete owner, native primitive/cache and dynamic P effects with no consumed-chain bytes in its selected callbacks. -/
theorem owner_schedule {Metadata Result : Type} (source : FixedHkdfSha512NoSaltSource)
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (kdf : KdfSource source backend)
    (target : RatchetChain) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (client : OracleComp RawCtxMixedOwner.SourceSpec Result) (state : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ backend
      ((simulateQ (RawCtxMixedOwner.ownerImpl senderId decode) client).run (RawCtxChainOwner.nativeState (nativeKernel target) state)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel target)) <$>
        (simulateQ (RawCtxChainOwner.ownerImpl (calls backend
          (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest target))) senderId decode) client).run state := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    rw [owner_step_source source backend kdf, map_bind, bind_map_left]
    exact bind_congr fun result => ih result.1 result.2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.receive_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.receive_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.send_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.send_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.send_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.receive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.receive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_schedule

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric
