-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsNativeKdf
/-! The original native send and receive execute exactly the interpreted direction-indexed controllers. The complete receive search, skipped storage, rollback, retries and primitive/platform journal effects are retained by the generic chain transport. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (backend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
/-- The actual journal KDF is one opaque-cell step with the exact counter and frame state. -/
theorem receive_kdf (handle : ChainH) :
    RawCtxInterpretedReceive.decodeResponse <$> receiveNative (backend setup codec reserve)
      (.inl (RawCtxChainSend.nativeRequest ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) handle))) =
      (fun reply => ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) reply.1, reply.2)) <$> receiveLabelsH (productionCell setup.source root) (backend setup codec reserve) (.inl handle) := by
  simp only [receiveNative, QueryImpl.compose, RawCtxWholeOwner.adapter,
    RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter, RawCtxMixedOwner.receiveLift,
    OracleSpec.query, simulateQ_query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map, receiveLabelsH]
  exact frame_kdf setup codec reserve root handle

/-- Sending uses the identical actual counted KDF callback. -/
theorem send_kdf (handle : ChainH) :
    RawCtxInterpretedReceive.decodeResponse <$> sendNative (backend setup codec reserve)
      (.inl (RawCtxChainSend.nativeRequest ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) handle))) =
      (fun reply => ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) reply.1, reply.2)) <$> sendLabelsH (productionCell setup.source root) (backend setup codec reserve) (.inl handle) :=
  receive_kdf setup codec reserve root handle

/-- Opening uses only the real material, frame and context, without examining chain bytes. -/
theorem receive_open (pending : RawCtxInterpretedOpening.Opening ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    receiveNative (backend setup codec reserve) (.inr (RawCtxInterpretedOpening.toNative
      (RawCtxChainInterpretation.mapOpeningChains ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) pending))) =
      receiveLabelsH (productionCell setup.source root) (backend setup codec reserve) (.inr pending) := by
  exact congrArg (simulateQ (backend setup codec reserve ∘ₛ RawCtxMixedOwner.receiveAdapter))
    (RawCtxChainOpeningArguments.adapter_chains ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) (fun _ => RawCtxSelectedChain.unusedChain)
      ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) (fun _ => RawCtxSelectedChain.unusedChain) pending)

/-- Sealing uses the actual callback and leaves the hidden chain out of its arguments. -/
theorem send_seal (pending : RawCtxChainSend.Seal ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext) :
    sendNative (backend setup codec reserve) (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) pending))) =
      sendLabelsH (productionCell setup.source root) (backend setup codec reserve) (.inr pending) := rfl

theorem send_native (entry : KernelH) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendNative (backend setup codec reserve))
      (RawCtxSourceSend.send (renderKernel setup.source root entry) context) =
      (fun result => (renderKernel setup.source root result.1, result.2)) <$>
        simulateQ (sendLabelsH (productionCell setup.source root) (backend setup codec reserve))
          (RawCtxChainSend.execute entry context) := by
  rw [renderKernel, RawCtxInterpretedSend.send_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainSend.execute_native ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)))
    (sendLabelsH (productionCell setup.source root) (backend setup codec reserve))
    (sendNative (backend setup codec reserve) ∘ₛ RawCtxInterpretedSend.nativeAdapter)
    ?_ ?_ entry context
  · rw [mapped, Functor.map_map]
    rfl
  · exact fun request => (simulateQ_map (sendNative (backend setup codec reserve))
      ((RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).query
        (.inl (RawCtxChainSend.nativeRequest ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (sendNative (backend setup codec reserve))
            (.inl (RawCtxChainSend.nativeRequest ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) request))))).trans (send_kdf setup codec reserve root request))
  · exact fun pending => (simulateQ_spec_query (sendNative (backend setup codec reserve)) _).trans
      (send_seal setup codec reserve root pending)

/-- Every actual dynamic receive keeps its skipped derivations, optional opening, rollback and full native/P effects while carrying an opaque consumed-chain slot. -/
theorem receive_native (entry : KernelH) (requested : U64) (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveNative (backend setup codec reserve))
      (RawCtxOwnerOracle.receive (renderKernel setup.source root entry) requested context) =
      (fun result => (renderKernel setup.source root result.1, result.2)) <$>
        simulateQ (receiveLabelsH (productionCell setup.source root) (backend setup codec reserve))
          (RawCtxChainReceive.execute entry requested context) := by
  rw [renderKernel, RawCtxInterpretedReceive.receive_native, simulateQ_map, ← QueryImpl.simulateQ_compose]
  have mapped := RawCtxChainReceive.execute_native ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain))) ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)))
    (receiveLabelsH (productionCell setup.source root) (backend setup codec reserve))
    (receiveNative (backend setup codec reserve) ∘ₛ RawCtxInterpretedReceive.nativeAdapter)
    ?_ ?_ entry requested context
  · simpa only [Functor.map_map, renderKernel] using congrArg
      (fun work => (fun result => (ConcreteRatchetKernel.mk result.1, result.2)) <$> work) mapped
  · exact fun request => (simulateQ_map (receiveNative (backend setup codec reserve))
      ((RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).query
        (.inl (RawCtxChainSend.nativeRequest ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) request)))) RawCtxInterpretedReceive.decodeResponse).trans
        ((congrArg (fun work => RawCtxInterpretedReceive.decodeResponse <$> work)
          (simulateQ_spec_query (receiveNative (backend setup codec reserve))
            (.inl (RawCtxChainSend.nativeRequest ((fun chain => CellService.realize setup.source (CellService.ofRoot setup.source root) (chainHandle chain)) request))))).trans (receive_kdf setup codec reserve root request))
  · exact fun pending => (simulateQ_spec_query (receiveNative (backend setup codec reserve)) _).trans
      (receive_open setup codec reserve root pending)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receive_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receive_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.send_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.send_kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receive_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.send_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.send_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.send_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.send_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receive_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.receive_native
