-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordRecords
import BeaconcryptCore.Computational.CborRecordWorldCursor
/-! Ordinary live records retain the original public length guard, physical World owner routing, stateful frame allocation and reached platform/World state. The cursor uses only public send counters; it never renders a chain or selected root. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
section Ordinary
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The original guard sees only actual sender identifiers and send counters of the opaque storage. -/
def shellH (before : WorldH n) : CborRecordWorldClient.Shell :=
  ⟨before.server.map fun server => ⟨server.sender, fun keyId =>
      (server.records.server.peers keyId).map fun peer => peer.kernel.control.send_sequence.val⟩,
    fun owner => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established shell kernel => some ⟨shell.identityKeyId, kernel.control.send_sequence.val⟩⟩

/-- Original public frame-size refusal occurs before the actual generic record controller. -/
noncomputable def guardedRecordH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O)
      (StateT (WorldH n) (StateT P (OracleComp (CellService.Spec + unifSpec)))) := fun query before =>
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shellH before) with
  | some reply => pure (reply, before)
  | none => (recordClientH setup codec reserveFrame route query).run before

/-- Ordinary record work jointly preserves its reached World and platform while retaining the rest of Native state. -/
noncomputable def recordWorkH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      ((PqxdhRecordLiftInterface.RecordSpec .O).Range query) :=
  nativeWorkH fun before =>
    (fun result => (result.1.1, { before with
      server := { before.server with world := { before.server.world with world := result.1.2 } }
      platform := result.2 })) <$>
      (((guardedRecordH setup codec reserveFrame route query).run before.server.world.world).run before.platform)

/-- Public Beacon indices route through their stored physical World owner; missing owners and every record result retain the source uniform mask. -/
noncomputable def recordH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O)
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => finishNativeH (recordWorkH setup codec reserveFrame route (.inl query))
  | .inr (owner, .inl plaintext) => do
      let before ← getNativeH
      match before.beacons[owner]? with
      | none => pure none
      | some selected =>
          finishNativeH (recordWorkH setup codec reserveFrame route (.inr (selected.worldOwner, .inl plaintext)))
  | .inr (owner, .inr raw) => do
      let before ← getNativeH
      match before.beacons[owner]? with
      | none => pure .None
      | some selected =>
          finishNativeH (recordWorkH setup codec reserveFrame route (.inr (selected.worldOwner, .inr raw)))

end Ordinary
#guard_full_output_values recordH includes [CborRecordWorldClient.refusal, nativeBackendH, recordClientH]
#guard_full_output_values shellH excludes [renderKernel, renderNative]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.guardedRecordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.guardedRecordH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordH
