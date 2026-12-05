-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary
import BeaconcryptCore.Computational.RawCtxSelectedChain
/-! Opaque live-chain callbacks use the actual dynamic ordinary native backend. The hidden KDF response is supplied without its consumed input, while the original native KDF counter is charged once. Every known KDF, seal, open, CTX query and writer/reserve effect keeps its complete original stateful computation. This is local real-source transport, not an alias/freshness or selected-relevance claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic
open RawCtxSelectedChain (Slot Kernel interpret nativeKernel)
open RawCtxChainInterpretation RawCtxMaterialInterpretation
open PqxdhServerAuthExperiment (Setup Codec)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def receiveNative (backend : QueryImpl RawCtxMixedOwner.NativeSpec m) :
    QueryImpl (RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted) m :=
  (backend ∘ₛ RawCtxMixedOwner.receiveAdapter) ∘ₛ RawCtxWholeOwner.adapter

noncomputable def sendNative (backend : QueryImpl RawCtxMixedOwner.NativeSpec m) :
    QueryImpl (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) m :=
  (backend ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter

noncomputable def derive (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (challenge : RatchetKdfResponse) : Slot → StateT PqxdhRecordLiftWorld.Primitive m (Slot × RatchetMaterial)
  | .hidden => fun before => pure ((.known (RawCtxInterpretedReceive.decodeResponse challenge).1,
      (RawCtxInterpretedReceive.decodeResponse challenge).2),
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)
  | .known chain => (fun output => (.known (RawCtxInterpretedReceive.decodeResponse output).1,
      (RawCtxInterpretedReceive.decodeResponse output).2)) <$> backend (.inl (RawCtxChainSend.nativeRequest chain))

noncomputable def receiveLabels (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (challenge : RatchetKdfResponse) :
    QueryImpl (RawCtxChainReceive.ReceiveSpec Slot Slot RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl slot => derive backend challenge slot
  | .inr pending => receiveNative backend (.inr (RawCtxInterpretedOpening.toNative
      (mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def sendLabels (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (challenge : RatchetKdfResponse) :
    QueryImpl (RawCtxChainSend.SendSpec Slot Slot RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl slot => derive backend challenge slot
  | .inr pending => sendNative backend (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

omit [LawfulMonad m] in
/-- The full dynamic opening adapter never reads either chain payload; original optional openings and external poststates remain identical. -/
theorem receive_open (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (target : RatchetChain) (challenge : RatchetKdfResponse)
    (pending : RawCtxInterpretedOpening.Opening Slot Slot RatchetMaterial RawCtxWholeOwner.OpenContext) :
    receiveNative backend (.inr (RawCtxInterpretedOpening.toNative
      (mapOpeningChains (interpret target) (interpret target) pending))) =
      receiveLabels backend challenge (.inr pending) := by
  exact congrArg (simulateQ (backend ∘ₛ RawCtxMixedOwner.receiveAdapter))
    (RawCtxChainOpeningArguments.adapter_chains (interpret target) (fun _ => RawCtxSelectedChain.unusedChain)
      (interpret target) (fun _ => RawCtxSelectedChain.unusedChain) pending)

omit [LawfulMonad m] in
/-- Actual dynamic sealing/writing receives material, sequence and context only; replacing unread chains preserves the entire allocator/writer computation and every failure. -/
theorem send_seal (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (target : RatchetChain) (challenge : RatchetKdfResponse)
    (pending : RawCtxChainSend.Seal Slot Slot RatchetMaterial RawCtxSourceSend.SealContext) :
    sendNative backend (.inr (RawCtxInterpretedSend.nativeSeal (RawCtxChainSend.nativeSeal (interpret target) (interpret target) pending))) =
      sendLabels backend challenge (.inr pending) := rfl

/-- The hidden-chain callback does not execute a KDF at secret bytes: it retains the supplied full response and the literal original one-call native charge, leaving complete P unchanged. -/
theorem hidden_derive (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp)))
    (challenge : RatchetKdfResponse) (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    ((derive backend challenge .hidden).run before).run previous =
      pure (((.known (RawCtxInterpretedReceive.decodeResponse challenge).1, (RawCtxInterpretedReceive.decodeResponse challenge).2),
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before), previous) := rfl

/-- The actual source KDF at an opaque chain equals this target-free dynamic callback with its exact full response and original primitive/P poststate. -/
theorem receive_kdf (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain) (slot : Slot) :
    RawCtxInterpretedReceive.decodeResponse <$>
      receiveNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (.inl (RawCtxChainSend.nativeRequest (interpret target slot))) =
      (fun reply => (interpret target reply.1, reply.2)) <$>
        receiveLabels (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) (.inl slot) := by
  simp only [receiveNative, QueryImpl.compose, RawCtxWholeOwner.adapter,
    RawCtxMixedOwner.receiveAdapter, OracleSpec.query, simulateQ_query]
  cases slot with
  | hidden => rfl
  | known chain =>
    simp only [receiveLabels, derive, interpret, Functor.map_map]
    rfl

/-- Sending uses the same literal counted dynamic KDF branch as receiving. -/
theorem send_kdf (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain) (slot : Slot) :
    RawCtxInterpretedReceive.decodeResponse <$>
      sendNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (.inl (RawCtxChainSend.nativeRequest (interpret target slot))) =
      (fun reply => (interpret target reply.1, reply.2)) <$>
        sendLabels (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) (.inl slot) :=
  receive_kdf setup codec reserve target slot

/-- The complete actual dynamic send uses an opaque chain slot, preserving its exact writer/reserve poststate and source advancement on every failed seal. -/
theorem send_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RatchetChain) (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve))
      (RawCtxSourceSend.send (nativeKernel target entry) context) =
      (fun result => (nativeKernel target result.1, result.2)) <$>
        simulateQ (sendLabels (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)))
          (RawCtxChainSend.execute entry context) := by
  rw [nativeKernel, RawCtxInterpretedSend.send_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainSend.execute_native (interpret target) (interpret target)
    (sendLabels (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)))
    (sendNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) ∘ₛ RawCtxInterpretedSend.nativeAdapter)
    ?_ ?_ entry context
  · rw [mapped, Functor.map_map]
    rfl
  · exact fun request => (simulateQ_map (sendNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve))
      ((RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret target request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (sendNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve))
            (.inl (RawCtxChainSend.nativeRequest (interpret target request))))).trans (send_kdf setup codec reserve target request))
  · exact fun pending => (simulateQ_spec_query (sendNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)) _).trans
      (send_seal _ target _ pending)

/-- Every actual dynamic receive keeps its skipped derivations, optional opening, rollback and full native/P effects while carrying an opaque consumed-chain slot. -/
theorem receive_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RatchetChain) (entry : Kernel) (requested : U64) (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve))
      (RawCtxOwnerOracle.receive (nativeKernel target entry) requested context) =
      (fun result => (nativeKernel target result.1, result.2)) <$>
        simulateQ (receiveLabels (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)))
          (RawCtxChainReceive.execute entry requested context) := by
  rw [nativeKernel, RawCtxInterpretedReceive.receive_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainReceive.execute_native (interpret target) (interpret target)
    (receiveLabels (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)))
    (receiveNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) ∘ₛ RawCtxInterpretedReceive.nativeAdapter)
    ?_ ?_ entry requested context
  · simpa only [Functor.map_map, nativeKernel] using congrArg
      (fun work => (fun result => (ConcreteRatchetKernel.mk result.1, result.2)) <$> work) mapped
  · exact fun request => (simulateQ_map (receiveNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve))
      ((RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret target request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (receiveNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve))
            (.inl (RawCtxChainSend.nativeRequest (interpret target request))))).trans (receive_kdf setup codec reserve target request))
  · exact fun pending => (simulateQ_spec_query (receiveNative (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)) _).trans
      (receive_open _ target _ pending)

noncomputable def calls (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (challenge : RatchetKdfResponse) : RawCtxChainOwner.Calls Kernel (StateT PqxdhRecordLiftWorld.Primitive m) :=
  { receive := fun entry requested context => simulateQ (receiveLabels backend challenge) (RawCtxChainReceive.execute entry requested context)
    send := fun entry context => simulateQ (sendLabels backend challenge) (RawCtxChainSend.execute entry context) }


/-- One complete original send/raw owner callback preserves its optional reply, raw-attempt metadata and all counted dynamic backend/P effects under opaque-chain interpretation. -/
theorem owner_step_source {Metadata : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RatchetChain) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (state : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      ((RawCtxMixedOwner.ownerImpl senderId decode query).run (RawCtxChainOwner.nativeState (nativeKernel target) state)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel target)) <$>
        (RawCtxChainOwner.ownerImpl (calls (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target))) senderId decode query).run state :=
  RawCtxChainOwner.owner_native (nativeKernel target)
    (calls (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)))
    (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
    (receive_source setup codec reserve target) (send_source setup codec reserve target) senderId decode query state

/-- Arbitrary adaptive actual send/raw owner work retains the complete owner, native primitive/cache and dynamic P effects with no consumed-chain bytes in its selected callbacks. -/
theorem owner_schedule {Metadata Result : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RatchetChain) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (client : OracleComp RawCtxMixedOwner.SourceSpec Result) (state : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      ((simulateQ (RawCtxMixedOwner.ownerImpl senderId decode) client).run (RawCtxChainOwner.nativeState (nativeKernel target) state)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel target)) <$>
        (simulateQ (RawCtxChainOwner.ownerImpl (calls (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target))) senderId decode) client).run state := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    rw [owner_step_source, map_bind, bind_map_left]
    exact bind_congr fun result => ih result.1 result.2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.hidden_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.hidden_derive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.send_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receive_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.owner_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.owner_step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.owner_schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.owner_schedule

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic
