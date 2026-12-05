-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceFrameFields
/-! The actual view, read and private KEM disclosure callbacks preserve exact root-reference fields before choosing a cell world. Read decisions remain arbitrary; only their fixed reached Word state is framed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem source_view_frame (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Handle × StateH n source P KemSK)
    (supported : result ∈ support (viewQueryH.run before)) : ReferenceFrame before result.2 := by
  simp only [viewQueryH, StateT.run, mem_support_pure_iff] at supported
  exact supported.symm ▸ mask_frame before

theorem source_read_frame {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × StateH n source P KemSK)
    (supported : result ∈ support ((readQueryH created credential target transcript request).run before)) :
    ReferenceFrame before result.2 := by
  simp only [readQueryH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨reply, _first, rfl⟩ := supported
  exact mask_frame before

theorem source_kem_frame {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (handle : Nat) (before : StateH n source P KemSK) (result : Option KemSK × StateH n source P KemSK)
    (supported : result ∈ support ((kemQueryH setup selected pairs publicKey challenge handle).run before)) :
    ReferenceFrame before result.2 :=
  kem_frame setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_view_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_view_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_read_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_read_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_kem_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_kem_frame
