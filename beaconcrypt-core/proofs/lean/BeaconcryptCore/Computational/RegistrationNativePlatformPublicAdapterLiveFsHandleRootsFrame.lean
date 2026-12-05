-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRetained
/-! Actual World, platform, classical backend and private KEM work preserve the root cache, current references, live token list and permanent receipts. These derived local field facts transport the complete invariant without constraining unrelated World or provider state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Ordinary native/provider work preserves exactly the root references, live token list, cache and permanent receipts. -/
structure ReferenceFrame (before after : StateH n source P KemSK) : Prop where
  cache : after.2 = before.2
  roots : after.1.1.roots = before.1.1.roots
  sessions : after.1.1.server.sessions = before.1.1.server.sessions
  reads : after.1.2.2 = before.1.2.2

/-- An unchanged state preserves these exact private fields. -/
theorem referenceFrame_refl (before : StateH n source P KemSK) : ReferenceFrame before before := ⟨rfl, rfl, rfl, rfl⟩

/-- Consecutive literal field frames compose without assumptions about provider bytes or World state. -/
theorem referenceFrame_trans (before middle after : StateH n source P KemSK)
    (first : ReferenceFrame before middle) (second : ReferenceFrame middle after) : ReferenceFrame before after :=
  ⟨second.cache.trans first.cache, second.roots.trans first.roots,
    second.sessions.trans first.sessions, second.reads.trans first.reads⟩

/-- Exact local field preservation transports all four invariant fields, retaining each receipt's own map. -/
theorem referenceFrame_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (before after : StateH n source P KemSK)
    (prior : InvW hmac before) (frame : ReferenceFrame before after) : InvW hmac after := by
  exact ⟨frame.cache.symm ▸ prior.cacheKinds,
    frame.cache.symm ▸ live_native_frame hmac before.2.1 before.1.1 after.1.1 prior.live frame.roots frame.sessions,
    frame.cache.symm ▸ frame.reads.symm ▸ prior.saved,
    frame.cache.symm ▸ frame.reads.symm ▸ prior.replies⟩

/-- Actual World-only work preserves all root references and receipt fields while retaining its reached World. -/
theorem world_frame {Value : Type}
    (work : StateT (WorldH n) (OracleComp CellSpec) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((worldWorkH work).run before)) : ReferenceFrame before result.2 := by
  simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨reached, _reachedSupport, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The actual private KEM provider changes no native root, live token, cache or permanent receipt. -/
theorem provider_frame {Value : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) : ReferenceFrame before result.2 := by
  simp only [providerWorkH, StateT.run, support_map] at supported
  obtain ⟨reached, _reachedSupport, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Actual platform work preserves these same private reference coordinates. -/
theorem platform_frame {Value : Type} (work : StateT P ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) : ReferenceFrame before result.2 := by
  simp only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨reached, _reachedSupport, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The original post-call mask is a literal frame for all root-reference fields. -/
theorem mask_frame (before : StateH n source P KemSK) :
    ReferenceFrame before ((maskNativeH before.1.1, before.1.2), before.2) := ⟨rfl, rfl, rfl, rfl⟩

/-- The actual classical Server backend keeps every root-reference field while retaining its reached auxiliary state. -/
theorem primitive_other_frame {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    ReferenceFrame before result.2 := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨reached, _reachedSupport, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every actual early or unexposed KEM route preserves the literal root-reference fields. -/
theorem kem_frame {I : Type} {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge exposed query).run before)) :
    ReferenceFrame before result.2 := by
  rcases query with (other | publicQuery) | (pool | key)
  · exact provider_frame _ before result supported
  · exact provider_frame _ before result supported
  · exact provider_frame _ before result supported
  · cases exposed <;> exact provider_frame _ before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ReferenceFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.ReferenceFrame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_refl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_trans
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.world_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.world_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.platform_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.platform_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.mask_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.mask_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.primitive_other_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.primitive_other_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.provider_frame]
