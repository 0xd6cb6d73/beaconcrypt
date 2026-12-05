-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSigning
/-! Concrete Server completion leaves preserve the private root map, live tokens, pinned cache and immutable root-read history. Their actual World, platform, marker and signing effects remain unconstrained and are retained in the reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem simulate_frame {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (step : ∀ query state, ∀ actual ∈ support ((impl query).run state), ReferenceFrame state actual.2)
    (work : OracleComp spec Value) (before : StateH n source P KemSK)
    (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) : ReferenceFrame before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ referenceFrame_refl before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact referenceFrame_trans before actual.2 result.2 (step query before actual first)
        (ih actual.1 actual.2 result rest)

private theorem marker_frame (kind : RegistrationWorldAgreement.RecordCall) (charge : Bool)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((recordKindH kind charge).run before)) : ReferenceFrame before result.2 := by
  simp only [recordKindH, nativeWorkH, StateT.run, map_pure, mem_support_pure_iff] at supported
  cases supported
  exact ⟨rfl, rfl, rfl, rfl⟩

variable {I Reader Response E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

private theorem shared_frame (query : MldsaSharedNative.Spec.Domain)
    (before : StateH n source P KemSK) (result : MldsaSharedNative.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((sharedH setup codec query).run before)) : ReferenceFrame before result.2 := by
  cases query with
  | inl query => exact world_frame _ before result supported
  | inr query => exact world_frame _ before result supported

private theorem callbacks_frame (query : RegistrationRecordPrimitives.Spec.Domain)
    (before : StateH n source P KemSK) (result : RegistrationRecordPrimitives.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((recordCallbacksH setup codec query).run before)) : ReferenceFrame before result.2 := by
  simp only [recordCallbacksH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨first, firstSupport, second, secondSupport, rfl⟩ := supported
  exact referenceFrame_trans before first.2 second.2
    (simulate_frame _ (shared_frame setup codec) _ before first firstSupport)
    (marker_frame _ false first.2 second secondSupport)

variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))

private theorem seal_leaf_frame (query : (AdapterSealNative.Spec E).Domain)
    (before : StateH n source P KemSK) (result : (AdapterSealNative.Spec E).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((sealHandlerH setup codec view failure allocation query).run before)) :
    ReferenceFrame before result.2 := by
  cases query with
  | reserve stored capacity => exact platform_frame _ before result supported
  | aead plaintext associated nonce key =>
      simp only [sealHandlerH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact world_frame _ before actual first

/-- Actual extracted sealing preserves reference coordinates through both allocation and AEAD leaves and its reached marker. -/
theorem sealing_frame (request : record_effects.AeadSealRequest)
    (before : StateH n source P KemSK) (result : RustM AdapterSealNative.Output × StateH n source P KemSK)
    (supported : result ∈ support ((sealingH setup codec view failure allocation request).run before)) :
    ReferenceFrame before result.2 := by
  simp only [sealingH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨first, firstSupport, second, secondSupport, rfl⟩ := supported
  exact referenceFrame_trans before first.2 second.2
    (simulate_frame _ (seal_leaf_frame setup codec view failure allocation) _ before first firstSupport)
    (marker_frame .seal false first.2 second secondSupport)

omit primitives in
/-- The actual source hash changes its World cache and marker while preserving every root-reference coordinate. -/
theorem record_hash_frame (erased transcript : commitment.CommitmentTranscript)
    (before : StateH n source P KemSK) (result : RegistrationNativePlatformCommitment.HashReply × StateH n source P KemSK)
    (supported : result ∈ support ((recordHashH setup codec erased transcript).run before)) :
    ReferenceFrame before result.2 := by
  simp only [recordHashH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact callbacks_frame setup codec _ before actual first

omit primitives in
private theorem platform_program_frame {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ (fun query => platformWorkH (impl query)) work).run before)) :
    ReferenceFrame before result.2 :=
  simulate_frame _ (fun _ state actual possible => platform_frame _ state actual possible) work before result supported

omit primitives in
/-- The actual extracted response encoder preserves private reference fields for every configured platform outcome. -/
theorem encode_response_frame
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : StateH n source P KemSK)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((encodeResponseH writer view).run before)) : ReferenceFrame before result.2 :=
  platform_program_frame writer _ before result supported

omit primitives in
/-- The complete extracted record writer and its actual post-result marker preserve private reference fields. -/
theorem write_record_frame
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : StateH n source P KemSK)
    (result : RustM (core.option.Option (Slice U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((writeRecordH helper request).run before)) : ReferenceFrame before result.2 := by
  simp only [writeRecordH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨first, firstSupport, second, secondSupport, rfl⟩ := supported
  simp only [RegistrationNativePlatformSourceCompletion.writeWith, StateT.run_map, support_map] at firstSupport
  obtain ⟨actual, firstSupport, rfl⟩ := firstSupport
  exact referenceFrame_trans before actual.2 second.2
    (platform_program_frame helper _ before actual firstSupport)
    (marker_frame .write false actual.2 second secondSupport)

omit primitives in
/-- Both actual signing operations preserve private references while retaining their full counted World and chronological receipts. -/
theorem signing_frame (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationSigningShared.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((signingH credential query).run before)) : ReferenceFrame before result.2 := by
  cases query with
  | hash request => exact world_frame _ before result supported
  | sign request payload digest =>
      simp only [signingH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨first, firstSupport, second, secondSupport, rfl⟩ := supported
      have earlier := world_frame _ before first firstSupport
      simp only [nativeWorkH, StateT.run, map_pure, mem_support_pure_iff] at secondSupport
      cases secondSupport
      exact referenceFrame_trans before first.2 _ earlier ⟨rfl, rfl, rfl, rfl⟩

omit primitives in
/-- Actual typed kernel installation preserves all root-reference coordinates through successful and refused charged attempts. -/
theorem install_kernel_frame (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
    (before : StateH n source P KemSK) (result : Bool × StateH n source P KemSK)
    (supported : result ∈ support ((installKernelH key binding kernel).run before)) : ReferenceFrame before result.2 :=
  world_frame _ before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sealing_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sealing_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_hash_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_hash_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.encode_response_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.encode_response_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.write_record_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.write_record_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.signing_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.signing_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.install_kernel_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.install_kernel_frame
