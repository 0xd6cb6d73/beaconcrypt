-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard
/-! Original CBOR admission on the seed-free opaque-chain World reads only routes and sequence counters. Refusal and actual dynamic execution retain the exact source/platform effects with no consumed-chain value in the executable gate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (privateState native)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords (World)
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I}

def shell (before : World) : CborRecordWorldClient.Shell :=
  ⟨before.server.map fun server => ⟨server.sender, fun keyId =>
      (server.records.server.peers keyId).map fun peer => peer.kernel.control.send_sequence.val⟩,
    fun owner => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established ownerShell kernel => some ⟨ownerShell.identityKeyId, kernel.control.send_sequence.val⟩⟩

noncomputable def guarded (n : Nat) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT World (StateT P ProbComp)) := fun query before =>
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shell before) with
  | some reply => pure (reply, before)
  | none => (RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.handler n setup codec reserve challenge route query).run before

theorem shell_source (target : RatchetChain) (before : World) :
    CborRecordWorldCursor.worldShell (native (n := n) (RawCtxSelectedChain.nativeKernel target) before) = shell before :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.shell_source target (privateState before)

theorem query_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((guarded n setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route query).run before).run previous := by
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shell before) with
  | none =>
      simpa only [guarded, RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, shell_source, refused]
        using RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicRecords.query_source setup codec reserve target route query before previous
  | some reply =>
      simp only [guarded, RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, shell_source, refused]
      rfl

theorem program_source {Value : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))) work).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((simulateQ (guarded n setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [query_source setup codec reserve target route query before previous, bind_map_left]
      exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard.shell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard.shell_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard.program_source
