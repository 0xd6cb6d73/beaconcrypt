-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBeaconMaps
/-! Ordinary record derivation forwards only the actual known/step AST through the cell service. The complete native backend remains its original ProbComp with primitive, platform and frame state retained. The forwarding handler is certified only for NonReveal queries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {P KemSK E I Reader Response : Type} {base : OracleSpec I}

/-- Actual cell forwarding preserves the certificate only at a certified non-disclosure query. -/
theorem cell_query_quiet (query : CellSpec.Domain) (allowed : NonReveal query) (state : P × Frames) :
    ((cellH query).run state).AllQueriesSatisfy NonReveal := by
  apply state_lift_quiet
  simpa only [allQueriesSatisfy_query_iff] using allowed

/-- The actual chain derivation uses the restricted known/step certificate and retains both states. -/
theorem derive_cell_quiet (chain : ChainH) (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((deriveH cellH chain).run primitive).run state).AllQueriesSatisfy NonReveal := by
  change (((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)) <$>
    simulateQ cellH (chainStep chain)).run state).AllQueriesSatisfy NonReveal
  apply state_map_quiet
  intro previous
  exact quiet_simulate_run cellH NonReveal (fun query allowed => cell_query_quiet query allowed)
    (chainStep chain) (chain_quiet chain) previous

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The whole actual native frame backend forwards its complete source result through ordinary coins. -/
theorem native_backend_quiet (query : RawCtxMixedOwner.NativeSpec.Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((nativeBackendH setup codec reserve query).run primitive).run state).AllQueriesSatisfy NonReveal := coins_quiet _

/-- The actual receive-native adapter AST is interpreted through the complete quiet native backend. -/
theorem receive_native_quiet
    (query : (RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative
      (nativeBackendH setup codec reserve) query).run primitive).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative QueryImpl.compose
  apply quiet_simulate_run2 _ (fun _ => True) _ _ (all_queries _)
  intro request _ current previous
  exact quiet_simulate_run2 _ (fun _ => True) (fun query _ => native_backend_quiet setup codec reserve query)
    _ (all_queries _) current previous

/-- The actual send-native adapter AST uses exactly the same source backend and reached states. -/
theorem send_native_quiet
    (query : (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative
      (nativeBackendH setup codec reserve) query).run primitive).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative QueryImpl.compose
  apply quiet_simulate_run2 _ (fun _ => True) _ _ (all_queries _)
  intro request _ current previous
  exact quiet_simulate_run2 _ (fun _ => True) (fun query _ => native_backend_quiet setup codec reserve query)
    _ (all_queries _) current previous

/-- Receive labels use restricted cell derivation or the literal native opening adapter. -/
theorem receive_labels_quiet
    (query : (RawCtxChainReceive.ReceiveSpec ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((receiveLabelsH cellH (nativeBackendH setup codec reserve) query).run primitive).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl chain => exact derive_cell_quiet chain primitive state
  | inr pending =>
    exact receive_native_quiet setup codec reserve (.inr (RawCtxInterpretedOpening.toNative
      (RawCtxChainInterpretation.mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain)
        (fun _ => RawCtxSelectedChain.unusedChain) pending))) primitive state

/-- Send labels use restricted cell derivation or the literal native seal adapter. -/
theorem send_labels_quiet
    (query : (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    (((sendLabelsH cellH (nativeBackendH setup codec reserve) query).run primitive).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl chain => exact derive_cell_quiet chain primitive state
  | inr pending =>
    exact send_native_quiet setup codec reserve (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain)
        (fun _ => RawCtxSelectedChain.unusedChain) pending))) primitive state

/-- The entire actual receive controller retains every cached/future/look-ahead branch. -/
theorem receive_call_quiet (entry : KernelH) (requested : U64) (context : RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((callsH cellH (nativeBackendH setup codec reserve)).receive entry requested context).run primitive).run state).AllQueriesSatisfy NonReveal :=
  quiet_simulate_run2 _ (fun _ => True) (fun query _ => receive_labels_quiet setup codec reserve query)
    _ (all_queries _) primitive state

/-- The entire actual send controller retains its original continuation and payload behavior. -/
theorem send_call_quiet (entry : KernelH) (context : RawCtxSourceSend.SealContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (state : P × Frames) :
    ((((callsH cellH (nativeBackendH setup codec reserve)).send entry context).run primitive).run state).AllQueriesSatisfy NonReveal :=
  quiet_simulate_run2 _ (fun _ => True) (fun query _ => send_labels_quiet setup codec reserve query)
    _ (all_queries _) primitive state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.cell_query_quiet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.cell_query_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.derive_cell_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.derive_cell_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.native_backend_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.native_backend_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.receive_native_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.receive_native_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_native_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_native_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.receive_labels_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.receive_labels_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_labels_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_labels_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.receive_call_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.receive_call_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_call_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.send_call_quiet
