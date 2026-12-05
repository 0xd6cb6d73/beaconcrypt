-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic
/-! Complete dynamic owner calls retain the selected predecessor as a partial row. Both directions preserve every source counter, material, control, opening failure and dynamic writer effect while keeping the consumed chain opaque, including predecessor retries and cycles. A reached target-independent sampler and alias-loss composition remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls
open RawCtxSelectedChain (Slot Kernel interpret nativeKernel)
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic
  (nativeBackend receiveLabels sendLabels receive_kdf send_kdf receive_open send_seal)
variable {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def response (prior : Prior) (entry : Entry) (target : RootOutput) : RatchetKdfResponse :=
  RawCtxKdfRequestTable.fullResponse (RawCtxSelectedParentTable.lookup prior entry target
    (RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain target))))

theorem send_source
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (current : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendNative (nativeBackend backend prior entry target))
      (RawCtxSourceSend.send (nativeKernel (RawCtxFreshChainCut.concreteChain target) current) context) =
      (fun result => (nativeKernel (RawCtxFreshChainCut.concreteChain target) result.1, result.2)) <$>
        simulateQ (sendLabels backend prior entry (response prior entry target))
          (RawCtxChainSend.execute current context) := by
  rw [nativeKernel, RawCtxInterpretedSend.send_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainSend.execute_native
    (interpret (RawCtxFreshChainCut.concreteChain target)) (interpret (RawCtxFreshChainCut.concreteChain target))
    (sendLabels backend prior entry (response prior entry target))
    (sendNative (nativeBackend backend prior entry target) ∘ₛ RawCtxInterpretedSend.nativeAdapter)
    ?_ ?_ current context
  · rw [mapped, Functor.map_map]
    rfl
  · exact fun request => (simulateQ_map (sendNative (nativeBackend backend prior entry target))
      ((RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret (RawCtxFreshChainCut.concreteChain target) request))))
        RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (sendNative (nativeBackend backend prior entry target))
            (.inl (RawCtxChainSend.nativeRequest (interpret (RawCtxFreshChainCut.concreteChain target) request))))).trans
            (send_kdf backend prior entry target request))
  · exact fun pending => (simulateQ_spec_query (sendNative (nativeBackend backend prior entry target)) _).trans
      (send_seal backend prior entry target _ pending)

theorem receive_source
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (current : Kernel) (requested : U64)
    (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveNative (nativeBackend backend prior entry target))
      (RawCtxOwnerOracle.receive (nativeKernel (RawCtxFreshChainCut.concreteChain target) current) requested context) =
      (fun result => (nativeKernel (RawCtxFreshChainCut.concreteChain target) result.1, result.2)) <$>
        simulateQ (receiveLabels backend prior entry (response prior entry target))
          (RawCtxChainReceive.execute current requested context) := by
  rw [nativeKernel, RawCtxInterpretedReceive.receive_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainReceive.execute_native
    (interpret (RawCtxFreshChainCut.concreteChain target)) (interpret (RawCtxFreshChainCut.concreteChain target))
    (receiveLabels backend prior entry (response prior entry target))
    (receiveNative (nativeBackend backend prior entry target) ∘ₛ RawCtxInterpretedReceive.nativeAdapter)
    ?_ ?_ current requested context
  · simpa only [Functor.map_map, nativeKernel] using congrArg
      (fun work => (fun result => (ConcreteRatchetKernel.mk result.1, result.2)) <$> work) mapped
  · exact fun request => (simulateQ_map (receiveNative (nativeBackend backend prior entry target))
      ((RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret (RawCtxFreshChainCut.concreteChain target) request))))
        RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (receiveNative (nativeBackend backend prior entry target))
            (.inl (RawCtxChainSend.nativeRequest (interpret (RawCtxFreshChainCut.concreteChain target) request))))).trans
            (receive_kdf backend prior entry target request))
  · exact fun pending => (simulateQ_spec_query (receiveNative (nativeBackend backend prior entry target)) _).trans
      (receive_open backend prior entry target _ pending)

noncomputable def calls
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse) :
    RawCtxChainOwner.Calls Kernel (StateT PqxdhRecordLiftWorld.Primitive m) :=
  { receive := fun current requested context => simulateQ (receiveLabels backend prior entry challenge)
      (RawCtxChainReceive.execute current requested context)
    send := fun current context => simulateQ (sendLabels backend prior entry challenge)
      (RawCtxChainSend.execute current context) }

theorem owner_source {Metadata : Type}
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (nativeBackend backend prior entry target)
      ((RawCtxMixedOwner.ownerImpl senderId decode query).run
        (RawCtxChainOwner.nativeState (nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel (RawCtxFreshChainCut.concreteChain target))) <$>
        (RawCtxChainOwner.ownerImpl (calls backend prior entry (response prior entry target)) senderId decode query).run before :=
  RawCtxChainOwner.owner_native (nativeKernel (RawCtxFreshChainCut.concreteChain target))
    (calls backend prior entry (response prior entry target)) (nativeBackend backend prior entry target)
    (receive_source backend prior entry target) (send_source backend prior entry target) senderId decode query before

theorem program_source {Metadata Value : Type}
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))
    (prior : Prior) (entry : Entry) (target : RootOutput) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec Value) (before : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (nativeBackend backend prior entry target)
      ((simulateQ (RawCtxMixedOwner.ownerImpl senderId decode) work).run
        (RawCtxChainOwner.nativeState (nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel (RawCtxFreshChainCut.concreteChain target))) <$>
        (simulateQ (RawCtxChainOwner.ownerImpl (calls backend prior entry (response prior entry target)) senderId decode) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, map_bind]
      rw [owner_source backend prior entry target senderId decode query before, bind_map_left]
      exact bind_congr fun result => ih result.1 result.2

variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}

theorem source_program {Metadata Value : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (address : PqxdhJointKdf.JointKdfAddress)
    (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec Value) (before : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
      ((simulateQ (RawCtxMixedOwner.ownerImpl senderId decode) work).run
        (RawCtxChainOwner.nativeState
          (nativeKernel (RawCtxFreshChainCut.concreteChain
            (PqxdhOrderedChainHybrids.nextChain (PqxdhJointKdf.productionStream setup.source.crypto address)))) before)) =
      Prod.map id (RawCtxChainOwner.nativeState
        (nativeKernel (RawCtxFreshChainCut.concreteChain
          (PqxdhOrderedChainHybrids.nextChain (PqxdhJointKdf.productionStream setup.source.crypto address))))) <$>
        (simulateQ (RawCtxChainOwner.ownerImpl
          (calls (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
            (PqxdhJointKdf.productionStream setup.source.crypto)
            (RawCtxSelectedParentEntry.fromOutput address (PqxdhJointKdf.productionStream setup.source.crypto address))
            (response (PqxdhJointKdf.productionStream setup.source.crypto)
              (RawCtxSelectedParentEntry.fromOutput address (PqxdhJointKdf.productionStream setup.source.crypto address))
              (PqxdhOrderedChainHybrids.nextChain (PqxdhJointKdf.productionStream setup.source.crypto address))))
          senderId decode) work).run before := by
  have coupled := program_source (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
    (PqxdhJointKdf.productionStream setup.source.crypto)
    (RawCtxSelectedParentEntry.fromOutput address (PqxdhJointKdf.productionStream setup.source.crypto address))
    (PqxdhOrderedChainHybrids.nextChain (PqxdhJointKdf.productionStream setup.source.crypto address))
    senderId decode work before
  rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic.backend_source setup codec reserve address] at coupled
  exact coupled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.send_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.receive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.receive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.owner_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.source_program
