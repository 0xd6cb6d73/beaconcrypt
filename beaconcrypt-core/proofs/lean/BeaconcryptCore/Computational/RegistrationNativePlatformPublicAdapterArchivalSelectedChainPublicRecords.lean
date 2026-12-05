-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords
/-! Ordinary dynamic callbacks run on the public opaque-chain World without a seed table or use bits. Their temporary source reconstruction supplies only fixed empty bookkeeping; every record owner, primitive/cache coordinate, attempted frame and platform effect is retained. No entropy independence follows from this operational law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (State erase privateState native)
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I}
abbrev World := State RawCtxSelectedChain.Kernel

def rebuild {Value : Type} (result : (Value × RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.World n) × P) :=
  ((result.1.1, privateState (n := n) (erase result.1.2)), result.2)

theorem record_rebuild (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World) (previous : P) :
    rebuild <$>
      ((RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler setup codec reserve challenge route query).run
        (privateState (n := n) before)).run previous =
      ((RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler setup codec reserve challenge route query).run
        (privateState (n := n) before)).run previous := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.serverStep, StateT.run, privateState]
    cases before.server <;> simp only [map_pure, Functor.map_map] <;> rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.serverStep, StateT.run, privateState]
    cases before.server <;> simp only [map_pure, Functor.map_map] <;> rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.beaconStep, StateT.run, privateState]
    cases before.owners[owner]? <;> simp only [map_pure, Functor.map_map] <;> rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.beaconStep, StateT.run, privateState]
    cases before.owners[owner]? <;> simp only [map_pure, Functor.map_map] <;> rfl

noncomputable def handler (n : Nat) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT World (StateT P ProbComp)) := fun query before previous =>
  (fun result => ((result.1.1, erase result.1.2), result.2)) <$>
    ((RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler setup codec reserve challenge route query).run
      (privateState (n := n) before)).run previous

theorem query_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((handler n setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route query).run before).run previous := by
  unfold native
  rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.query_source]
  unfold handler
  simp only [StateT.run, Functor.map_map]
  have restored := congrArg
    (fun work => (fun result => ((result.1.1,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$> work)
    (record_rebuild (n := n) setup codec reserve
      (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route query before previous)
  simpa only [Functor.map_map, rebuild, StateT.run] using restored.symm

theorem program_source {Value : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))) work).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((simulateQ (handler n setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [query_source setup codec reserve target route query before previous, bind_map_left]
      exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.record_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.record_rebuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.program_source
