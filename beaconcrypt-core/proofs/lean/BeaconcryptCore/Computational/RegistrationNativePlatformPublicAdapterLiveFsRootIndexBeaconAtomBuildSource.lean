-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView
import BeaconcryptCore.Computational.RegistrationNativeServerPublicContents
import BeaconcryptCore.Computational.RegistrationNativeServerBindingReceipt
import BeaconcryptCore.Computational.RegistrationNativeResponseCiphertext
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory

/-! Actual successful Build serialization retains the exact consumed token's public KEM ciphertext for every private root interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {P E I KemSK Reader Response : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

/-- Successful literal source Build obtains its response KEM ciphertext from its own pre-consumption token. -/
theorem source_build_ciphertext
    (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (encoded : alloc.vec.Vec U8)
    (before after : RegistrationServerFrontendCompiler.State n) (previous next : P)
    (supported : ((.ok (some (assigned, encoded)), after), next) ∈ support
      (((RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reservePeer sign helper
        (RegistrationNativePlatformConcreteSource.writer reserve) handle application).run before).run previous)) :
    ∃ token, before.sessions[handle]? = some (some token) ∧
      RegistrationNativeResponseCiphertext.EncodedFrom RegistrationNativePlatformConcreteSource.wire.encodeResponse
        token.agreement.pending.kem_ciphertext (TranscriptAuthParts.absSlice encoded) := by
  obtain ⟨cut, hashed, response, candidate, _binding, fields, written, _decoded⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.build coins setup codec view failure allocation
      erased reservePeer sign helper reserve handle application assigned encoded before after previous next supported
  obtain ⟨controlEq, pinEq, tokenEq, applicationEq⟩ := RegistrationNativeServerBindingReceipt.lookup_fields
    cut.current.control cut.pinned cut.token cut.plaintext cut.lookup cut.lookupStarted
  have selected := cut.occupancyResumed
  rw [PeerOwnership.completion_lookup_resume] at selected
  simp only [controlEq, pinEq, tokenEq, applicationEq] at selected
  obtain ⟨digest, resumed⟩ := RegistrationNativePlatformServerSdk.adHash_resume_receipt
    coins cut.pendingAd cut.located cut.hashed cut.lookupPlatform cut.hashPlatform cut.initial cut.adHashCalled
  have admitted : RegistrationAd.ServerAdmission cut.current.control cut.pinned
      (if cut.occupied then .Occupied else .Available) cut.token.agreement cut.plaintext cut.initial :=
    ⟨cut.pendingAd, digest, selected, resumed⟩
  have sourceFields := RegistrationNativeServerPublicContents.initial cut.current.control cut.pinned
    (if cut.occupied then .Occupied else .Available) cut.token.agreement cut.plaintext cut.initial admitted
  have taken := cut.tokenTaken
  have row : before.sessions[handle]? = some (some cut.token) := by
    cases slot : before.sessions[handle]? with
    | none => simp [RegistrationServerSdkSource.take, slot] at taken
    | some selected =>
      cases selected with
      | none => simp [RegistrationServerSdkSource.take, slot] at taken
      | some token =>
        have same := congrArg Prod.fst taken
        simp only [RegistrationServerSdkSource.take, slot, Option.some.injEq] at same
        rw [same]
  refine ⟨cut.token, row, response, written, ?_⟩
  exact fields.2.2.1.trans ((congrArg pqxdh.ServerRegistrationCandidate.kem_ciphertext candidate).trans sourceFields.2.2.2)

omit primitive in
/-- Every actual pre-take native token comes from the exact covered producer, for arbitrary private root values. -/
theorem restored_token_ciphertext {World : Type}
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (history : List RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered history store)
    (handle : Nat) (token : peer.ConsumedRegistration)
    (row : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store).sessions[handle]? =
      some (some token)) :
    ∃ binding ∈ history, binding.handle = handle ∧
      token.agreement.pending.kem_ciphertext = binding.accepted.pending.kem_ciphertext := by
  cases slot : store.sessions[handle]? with
  | none => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.getElem?_map, slot] at row
  | some selected =>
    cases selected with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.getElem?_map, slot] at row
    | some ready =>
      have same : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token roots ready = token := by
        simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
          List.getElem?_map, slot, Option.map_some, Option.some.injEq] using row
      obtain ⟨binding, present, handleEq, readyEq⟩ := covered handle ready slot
      refine ⟨binding, present, handleEq, ?_⟩
      rw [← same, readyEq]
      rfl

#guard_full_output_values source_build_ciphertext includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.build,
  RegistrationNativeServerPublicContents.initial,
  RegistrationNativePlatformServerSdk.adHash_resume_receipt]
#guard_full_output_values restored_token_ciphertext includes [
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.source_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.source_build_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.restored_token_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.restored_token_ciphertext
