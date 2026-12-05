-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGeneric
/-! A successful admitted atom read makes its own callback report carry a coordinate. Any root selected from that report retains the coordinate, independently of returned root-byte equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily (Admitted message)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (coordinate)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (report)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (lastTag lastOf RootT)

theorem report_singleton_atom {T KemSK : Type} (before after : List (WordRead T KemSK)) (read : WordRead T KemSK)
    (suffix : after.drop before.length = [read]) (atom : read.word = .atom) (allowed : Admitted read.original)
    (replied : ∃ value, read.reply = .Some value) : lastTag (report before after) = some (message read.original) := by
  obtain ⟨value, replied⟩ := replied
  simp only [report, suffix, List.map_cons, List.map_nil, coordinate, atom, allowed, ite_true,
    lastTag, List.foldl_cons, List.foldl_nil, replied]

theorem reported_root_tag {T KemSK : Type} (before after : List (WordRead T KemSK)) (read : WordRead T KemSK)
    (suffix : after.drop before.length = [read]) (atom : read.word = .atom) (allowed : Admitted read.original)
    (replied : ∃ value, read.reply = .Some value) (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs)
    (root : RootT) (selected : lastOf (observed, report before after) = some root) :
    root.2 = some (message read.original) := by
  have tagged := report_singleton_atom before after read suffix atom allowed replied
  unfold lastOf at selected
  obtain ⟨value, _present, same⟩ := Option.map_eq_some_iff.mp selected
  cases same
  exact tagged

open PqxdhKemIndCca
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The real successful Finish callback reports its own admitted reserved-atom coordinate. -/
theorem finish_report {Cache : Type}
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (packet : registration.ResponsePacket)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (found : before.1.1.1.beacons[index]? = some owner) (handle : owner.kemHandle = selected)
    (installed : ∃ pair, before.1.2.1.1.keys[selected]? = some pair)
    (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge) (application : Pqxdh.Bytes)
    (called : (.ok (some application), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential) selected pairs publicKey challenge candidate root exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup RegistrationNativeConcreteCodec.wire index (some packet))).run before)) :
    ∃ coordinate, lastTag (report before.1.2.2 after.1.2.2) = some coordinate := by
  obtain ⟨read, suffix, atom, allowed, replied⟩ := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.finish_atom
    configuration created credential selected pairs publicKey challenge candidate root exposed index owner packet before found handle installed target application after called
  exact ⟨message read.original, report_singleton_atom _ _ read suffix atom allowed replied⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.report_singleton_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.report_singleton_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.reported_root_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.reported_root_tag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_report
