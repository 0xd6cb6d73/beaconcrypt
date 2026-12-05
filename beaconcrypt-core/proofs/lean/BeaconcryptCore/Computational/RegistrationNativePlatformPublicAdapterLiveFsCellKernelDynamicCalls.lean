-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual frame-journal record operations driven by the opaque lineage cell service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle Kernel interpret nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic (derive productionCells)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames backend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)

noncomputable def receiveLabels :
    QueryImpl (RawCtxChainReceive.ReceiveSpec Handle Handle RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp))
  | .inl handle => derive (productionCells setup.source start) handle
  | .inr pending => receiveNative (backend setup codec reserve) (.inr (RawCtxInterpretedOpening.toNative
      (RawCtxChainInterpretation.mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def sendLabels :
    QueryImpl (RawCtxChainSend.SendSpec Handle Handle RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp))
  | .inl handle => derive (productionCells setup.source start) handle
  | .inr pending => sendNative (backend setup codec reserve) (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

/-- The actual journal KDF is one opaque-cell step with the exact counter and frame state. -/
theorem receive_kdf (handle : Handle) :
    RawCtxInterpretedReceive.decodeResponse <$> receiveNative (backend setup codec reserve)
      (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] handle))) =
      (fun reply => (interpret setup.source start [] reply.1, reply.2)) <$> receiveLabels setup codec reserve start (.inl handle) := by
  simp only [receiveNative, QueryImpl.compose, RawCtxWholeOwner.adapter,
    RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter, RawCtxMixedOwner.receiveLift,
    OracleSpec.query, simulateQ_query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map, receiveLabels]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.frame_kdf setup codec reserve start handle

/-- Sending uses the identical actual counted KDF callback. -/
theorem send_kdf (handle : Handle) :
    RawCtxInterpretedReceive.decodeResponse <$> sendNative (backend setup codec reserve)
      (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] handle))) =
      (fun reply => (interpret setup.source start [] reply.1, reply.2)) <$> sendLabels setup codec reserve start (.inl handle) :=
  receive_kdf setup codec reserve start handle

/-- Opening uses only the real material, frame and context, without examining chain bytes. -/
theorem receive_open (pending : RawCtxInterpretedOpening.Opening Handle Handle RatchetMaterial RawCtxWholeOwner.OpenContext) :
    receiveNative (backend setup codec reserve) (.inr (RawCtxInterpretedOpening.toNative
      (RawCtxChainInterpretation.mapOpeningChains (interpret setup.source start []) (interpret setup.source start []) pending))) =
      receiveLabels setup codec reserve start (.inr pending) := by
  exact congrArg (simulateQ (backend setup codec reserve ∘ₛ RawCtxMixedOwner.receiveAdapter))
    (RawCtxChainOpeningArguments.adapter_chains (interpret setup.source start []) (fun _ => RawCtxSelectedChain.unusedChain)
      (interpret setup.source start []) (fun _ => RawCtxSelectedChain.unusedChain) pending)

/-- Sealing uses the actual callback and leaves the hidden chain out of its arguments. -/
theorem send_seal (pending : RawCtxChainSend.Seal Handle Handle RatchetMaterial RawCtxSourceSend.SealContext) :
    sendNative (backend setup codec reserve) (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (interpret setup.source start []) (interpret setup.source start []) pending))) =
      sendLabels setup codec reserve start (.inr pending) := rfl

theorem send_source (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendNative (backend setup codec reserve))
      (RawCtxSourceSend.send (nativeKernel setup.source start [] entry) context) =
      (fun result => (nativeKernel setup.source start [] result.1, result.2)) <$>
        simulateQ (sendLabels setup codec reserve start)
          (RawCtxChainSend.execute entry context) := by
  rw [nativeKernel, RawCtxInterpretedSend.send_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainSend.execute_native (interpret setup.source start []) (interpret setup.source start [])
    (sendLabels setup codec reserve start)
    (sendNative (backend setup codec reserve) ∘ₛ RawCtxInterpretedSend.nativeAdapter)
    ?_ ?_ entry context
  · rw [mapped, Functor.map_map]
    rfl
  · exact fun request => (simulateQ_map (sendNative (backend setup codec reserve))
      ((RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (sendNative (backend setup codec reserve))
            (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] request))))).trans (send_kdf setup codec reserve start request))
  · exact fun pending => (simulateQ_spec_query (sendNative (backend setup codec reserve)) _).trans
      (send_seal setup codec reserve start pending)

/-- Every actual dynamic receive keeps its skipped derivations, optional opening, rollback and full native/P effects while carrying an opaque consumed-chain slot. -/
theorem receive_source (entry : Kernel) (requested : U64) (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveNative (backend setup codec reserve))
      (RawCtxOwnerOracle.receive (nativeKernel setup.source start [] entry) requested context) =
      (fun result => (nativeKernel setup.source start [] result.1, result.2)) <$>
        simulateQ (receiveLabels setup codec reserve start)
          (RawCtxChainReceive.execute entry requested context) := by
  rw [nativeKernel, RawCtxInterpretedReceive.receive_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainReceive.execute_native (interpret setup.source start []) (interpret setup.source start [])
    (receiveLabels setup codec reserve start)
    (receiveNative (backend setup codec reserve) ∘ₛ RawCtxInterpretedReceive.nativeAdapter)
    ?_ ?_ entry requested context
  · simpa only [Functor.map_map, nativeKernel] using congrArg
      (fun work => (fun result => (ConcreteRatchetKernel.mk result.1, result.2)) <$> work) mapped
  · exact fun request => (simulateQ_map (receiveNative (backend setup codec reserve))
      ((RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).query
        (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (receiveNative (backend setup codec reserve))
            (.inl (RawCtxChainSend.nativeRequest (interpret setup.source start [] request))))).trans (receive_kdf setup codec reserve start request))
  · exact fun pending => (simulateQ_spec_query (receiveNative (backend setup codec reserve)) _).trans
      (receive_open setup codec reserve start pending)



noncomputable def calls : RawCtxChainOwner.Calls Kernel (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp)) :=
  { receive := fun entry requested context => simulateQ (receiveLabels setup codec reserve start) (RawCtxChainReceive.execute entry requested context)
    send := fun entry context => simulateQ (sendLabels setup codec reserve start) (RawCtxChainSend.execute entry context) }

/-- The actual complete dynamic owner callback retains its original primitive, allocator, writer and frame journal. -/
theorem owner {Metadata : Type} (senderId : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (backend setup codec reserve)
      ((RawCtxMixedOwner.ownerImpl senderId decode query).run (RawCtxChainOwner.nativeState (nativeKernel setup.source start []) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source start [])) <$>
        (RawCtxChainOwner.ownerImpl (calls setup codec reserve start) senderId decode query).run before := by
  apply RawCtxChainOwner.owner_native
  · exact receive_source setup codec reserve start
  · exact send_source setup codec reserve start

#guard_full_output_values receive_kdf includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.frame_kdf]
#guard_full_output_values send_source includes [RawCtxChainSend.execute_native, send_kdf, send_seal]
#guard_full_output_values receive_source includes [RawCtxChainReceive.execute_native, receive_kdf, receive_open]
#guard_full_output_values owner includes [RawCtxChainOwner.owner_native, send_source, receive_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receiveLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receiveLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.sendLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.sendLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receive_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receive_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.send_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.send_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receive_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.send_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.send_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.send_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.receive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.calls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.owner
