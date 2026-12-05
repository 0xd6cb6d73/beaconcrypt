-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildRejoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrameWorld
/-! The actual Build invariant uses the roster left by its one-use token take. Fresh-current rejoin keeps every retained reference coherent through all success and failure outcomes. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}

/-- Rejoining an actually coherent remaining frontend preserves the complete invariant over the fresh reached World. -/
theorem rejoin_frontend_inv (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before current : StateH n source P KemSK)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (prior : InvW hmac before) (frame : ReferenceFrame before current)
    (remaining : StoredKnown hmac before.2.1 before.1.1.roots front) :
    InvW hmac (rejoinFrontendH front current) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∀ message handle, current.2.1 message = some handle → rootReferenceKind handle
    simpa only [frame.cache] using prior.cacheKinds
  · change LiveKnownH hmac current.2.1 (maskNativeH {current.1.1 with server := withFrontendH current.1.1.server front})
    rw [live_stored]
    change ∀ ready, some ready ∈ front.sessions → KnownH hmac current.2.1 ready.reference (current.1.1.roots ready.reference)
    simpa only [frame.cache, frame.roots, StoredKnown] using remaining
  · change ∀ entry ∈ current.1.2.2, LiveKnownH hmac current.2.1 entry.before.1
    simpa only [frame.cache, frame.reads] using prior.saved
  · change ∀ entry ∈ current.1.2.2, ∀ handle, entry.reply = some handle →
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.original ∧
        KnownH hmac current.2.1 (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key entry.original entry.word) handle
    simpa only [frame.cache, frame.reads] using prior.replies

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))


/-- Actual Build preserves coherent remaining tokens and every private receipt on all source outcomes. -/
theorem build_inv (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (supported : result ∈ support
      ((buildH setup codec credential view failure allocation erased reserve helper writer token application).run before)) :
    InvW setup.hmac result.2 := by
  rw [build_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  let starting : StateH n source P KemSK := ((maskNativeH before.1.1, before.1.2), before.2)
  have startInv : InvW setup.hmac starting := inv_mask setup.hmac before prior
  have frame := build_body_frame setup codec credential view failure allocation erased reserve helper writer
    token application starting actual first
  have roster := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFrameWorld.build_sessions
    adHashH pinSelectionH (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
    (buildServiceH setup codec credential view failure allocation erased helper writer)
    token application (frontendPartH starting.1.1.server) starting actual first
  have initialKnown : StoredKnown setup.hmac starting.2.1 starting.1.1.roots (frontendPartH starting.1.1.server) := by
    simpa only [StoredKnown, frontendPartH] using
      (live_stored setup.hmac starting.2.1 starting.1.1).mp startInv.live
  have remaining := (take_known setup.hmac starting.2.1 starting.1.1.roots token
    (frontendPartH starting.1.1.server) initialKnown).1
  have returnedKnown : StoredKnown setup.hmac starting.2.1 starting.1.1.roots actual.1.2 := by
    simpa only [StoredKnown, roster] using remaining
  exact rejoin_frontend_inv setup.hmac starting actual.2 actual.1.2 startInv frame returnedKnown

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_frontend_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_frontend_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_inv
