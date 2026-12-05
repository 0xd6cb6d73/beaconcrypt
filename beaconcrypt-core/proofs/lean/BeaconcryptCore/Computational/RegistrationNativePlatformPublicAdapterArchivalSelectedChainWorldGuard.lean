-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords
/-! The original source CBOR/refusal gate reads route and sequence fields only. Both refused and executed record requests preserve the same complete opaque-chain World and external platform state; no selected chain is a gate argument. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords (World M)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
open PqxdhRecordLiftInterface (RecordSpec)
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I}

def shell (before : World n) : CborRecordWorldClient.Shell :=
  ⟨before.server.map fun server => ⟨server.sender, fun keyId =>
      (server.records.server.peers keyId).map fun peer => peer.kernel.control.send_sequence.val⟩,
    fun owner => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established ownerShell kernel => some ⟨ownerShell.identityKeyId, kernel.control.send_sequence.val⟩⟩

noncomputable def guarded (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (RecordSpec .O) (M n P) := fun query before =>
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shell before) with
  | some reply => pure (reply, before)
  | none => (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.handler setup codec reserve challenge route query).run before

/-- The actual CBOR cursor reads precisely the opaque kernel's retained control fields, independently of the unavailable chain bytes. -/
theorem shell_source (target : RatchetChain) (before : World n) :
    CborRecordWorldCursor.worldShell (native (RawCtxSelectedChain.nativeKernel target) before) = shell before := by
  unfold CborRecordWorldCursor.worldShell shell
  simp only [native, Option.map_map, List.getElem?_map, Option.bind_map]
  congr 1
  · congr 1
    funext server
    simp only [Function.comp_def, nativeServer, RawCtxGenericRoleStorage.nativeServer, Option.map_map]
    rfl
  · funext owner
    cases found : before.owners[owner]? with
    | none => rfl
    | some phase => cases phase <;> rfl

/-- The original source gate commutes with the actual dynamic opaque-chain record interpreter on every refusal and every source result, retaining the full platform poststate. -/
theorem query_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (query : (RecordSpec .O).Domain)
    (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run
      (native (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((guarded setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route query).run before).run previous := by
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shell before) with
  | none =>
    simpa only [guarded, RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, shell_source, refused]
      using RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.query_source setup codec reserve target route query before previous
  | some reply =>
    simp only [guarded, RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, shell_source, refused]
    rfl

/-- Adaptive record histories retain the original refusal gate on every request and the complete actual World/platform computation on every result. -/
theorem program_source {Value : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (RecordSpec .O) Value)
    (before : World n) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))) work).run
      (native (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((simulateQ (guarded setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query_source setup codec reserve target route query before previous, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.shell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.shell_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldGuard.program_source
