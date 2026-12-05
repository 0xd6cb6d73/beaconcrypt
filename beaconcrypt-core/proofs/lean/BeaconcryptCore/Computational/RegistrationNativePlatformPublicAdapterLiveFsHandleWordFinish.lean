-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordFinishPost
/-! The complete root-reference Beacon Finish client delegates actual preparation, owner-specific agreement and opening/publication on the live opaque state. Local owners and environment commit only after every body result, while persistent root receipts and per-call observations keep their original source timing. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open PqxdhKemIndCca
section Finish
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

/-- Literal preparation and saved-owner delegation use the original root-reference Finish interface. -/
noncomputable def finishHandlerH (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source))
      (BM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl () => prepareFinishH setup index packet
  | .inr (owner, oneTime, .inl query) =>
      beaconDriverH setup selected pairs publicKey challenge exposed owner oneTime rootIndex query
  | .inr (owner, _, .inr ready) => beaconPostH setup wire index owner ready

/-- The complete actual Finish client retains the reached World, platform, provider, cache and saved trace at its delayed local commit. -/
noncomputable def finishObservedH (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    OM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)) :=
  beaconObservedWorkH (simulateQ
    (finishHandlerH setup selected pairs publicKey challenge exposed wire rootIndex index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client)

/-- One complete typed Finish returns the original reply and Fixed-guarded root observations in the view interface order. -/
noncomputable def finishH (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option Pqxdh.Bytes) × List (Option Handle)) :=
  runObservedH (finishObservedH setup selected pairs publicKey challenge exposed wire rootIndex index packet)

end Finish
#guard_full_output_values finishH includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client,
  beaconObservedWorkH, prepareFinishH, beaconDriverH, beaconPostH, runObservedH]
#guard_full_output_values finishH excludes [renderNative, renderKernel]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishObservedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishObservedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishH
