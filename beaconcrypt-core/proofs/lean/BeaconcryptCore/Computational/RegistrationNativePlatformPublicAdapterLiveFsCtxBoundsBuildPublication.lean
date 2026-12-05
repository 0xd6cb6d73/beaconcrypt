-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildInitial

/-! The actual outgoing response suffix has one literal hash, preserves credential work and every encoding/publication/install outcome, and submits no selected sealing plaintext. Typed installation retains its original internal administrative charge and guard transitions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface (PeerBinding)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E Encoded : Type}

/-- Real response signing uses the original counted sampler and chronological receipt, while only its explicit hash query consumes a CTX class. -/
theorem build_signing_class (kind : QueryClass) (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK) :
    ((signing credential query).run before).IsQueryBoundP (servicePredicate kind)
      (match query with | .hash _ => (match kind with | .hash => 1 | _ => 0) | _ => 0) := by
  cases query with
  | hash request => exact response_hash_class kind _ before
  | sign request payload digest =>
    simp only [signing, StateT.run_bind]
    refine isQueryBoundP_bind (n := 0) (m := 0) (sampled_word_class_bound kind _ before) ?_
    intro actual _supported
    simp only [signingReceipt, StateT.run, pure_bind]
    exact isQueryBoundP_pure _ _ _

/-- The extracted response writer retains its full platform and Rust outcomes while adding no CTX query. -/
theorem build_response_writer_class (kind : QueryClass)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK) :
    ((encodeResponse writer view).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith
  apply state_class_bound (fun _ => False) (servicePredicate kind) _ _ 0 0 (isQueryBoundP_false _ 0)
  intro query current
  simpa only [ite_false] using platform_class_bound kind (writer query) current

private theorem response_continue_class {Input : Type}
    (kind : QueryClass) (action : RustM Input)
    (next : Input → ServiceM n source P KemSK (RustM (core.result.Result (registration.PublishedServerResponse Encoded) pqxdh.ServerState))) (count : Nat)
    (bounded : ∀ value before, ((next value).run before).IsQueryBoundP (servicePredicate kind) count)
    (before : State n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.continueWith action next).run before).IsQueryBoundP
      (servicePredicate kind) count := by
  cases action with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok value => exact bounded value before

private theorem response_result_class {Input : Type}
    (kind : QueryClass) (action : RustM (core.result.Result Input pqxdh.ServerState))
    (next : Input → ServiceM n source P KemSK (RustM (core.result.Result (registration.PublishedServerResponse Encoded) pqxdh.ServerState)))
    (count : Nat)
    (bounded : ∀ value before, ((next value).run before).IsQueryBoundP (servicePredicate kind) count)
    (before : State n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.continueResult action next).run before).IsQueryBoundP
      (servicePredicate kind) count := by
  cases action with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok outcome => cases outcome with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok value => exact bounded value before

section Publication
variable (credential : RegistrationNativeMldsa.Credential source)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private theorem response_ready_class (kind : QueryClass) (pending : registration.ServerResponseReady)
    (before : State n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.ready (encodeResponse writer) pending).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold RegistrationNativePlatformServerPublication.ready
  apply response_continue_class kind
  intro view current
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 0) (m := 0) (build_response_writer_class kind writer view current) ?_
  intro actual _supported
  exact isQueryBoundP_pure _ _ _

private theorem response_sign_class (kind : QueryClass) (payload : MldsaTranscriptAuth.Payload)
    (digest : CtxDigest) (pending : registration.ServerResponseSigning) (before : State n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.signing (signing credential) (encodeResponse writer) payload digest pending).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold RegistrationNativePlatformServerPublication.signing
  apply response_continue_class kind
  intro request current
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 0) (m := 0) (build_signing_class kind credential (.sign request payload digest) current) ?_
  intro actual _supported
  exact response_result_class kind _ _ 0 (response_ready_class writer kind) actual.2

attribute [local irreducible] registration.ServerResponseHash.resume

private theorem response_program_class (kind : QueryClass) (pending : registration.ServerResponseHash)
    (before : State n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.program (signing credential) (encodeResponse writer) pending).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  unfold RegistrationNativePlatformServerPublication.program
  apply response_continue_class kind
  intro request current
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := (match kind with | .hash => 1 | _ => 0)) (m := 0)
    (build_signing_class kind credential (.hash request) current) ?_
  intro actual _supported
  exact response_result_class kind _ _ 0 (response_sign_class credential writer kind _ _) actual.2

/-- Actual private publication preserves its opaque kernel/result map and gives one hash with no seal or raw opening. -/
theorem build_publication_class (kind : QueryClass)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) (before : State n source P KemSK) :
    ((Publication.publish credential writer pending).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  unfold Publication.publish RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
  simpa only [StateT.run_map, isQueryBoundP_map_iff] using response_program_class credential writer kind _ before
end Publication

/-- The actual typed installer retains its one internal admin charge and all guard states without a CTX request. -/
theorem build_kernel_install_class (kind : QueryClass) (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) :
    ((installKernelWord keyId binding kernel).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simp only [installKernelWord, worldWork, nativeWork, StateT.run, map_pure]
  exact isQueryBoundP_pure _ _ _

/-- The original install controller enters the actual typed installer only on its original successful guard branch. -/
theorem build_install_class (kind : QueryClass) (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded)
    (before : State n source P KemSK) :
    ((Installation.install control published).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  unfold Installation.install RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  cases RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok outcome => cases outcome with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok reached =>
      dsimp only
      simp only [StateT.run_bind]
      refine isQueryBoundP_bind (n := 0) (m := 0) (build_kernel_install_class kind _ _ _ before) ?_
      intro actual _supported
      exact isQueryBoundP_pure _ _ _

/-- Every actual publication result reaches the same original zero-CTX install continuation. -/
theorem build_after_install_class (kind : QueryClass) (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) :
    ((Installation.after control outcome).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  cases outcome with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok published => exact build_install_class kind control published before

/-- Actual publication followed by one-use installation retains every reached state and original result at one hash. -/
theorem build_publish_install_class (kind : QueryClass) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) :
    ((Completion.publishInstall credential writer control response).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  unfold Completion.publishInstall
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := (match kind with | .hash => 1 | _ => 0)) (m := 0)
    (build_publication_class credential writer kind response before) ?_
  intro actual _supported
  exact build_after_install_class kind control actual.1 actual.2

/-- The original first-record continuation preserves refusal separately and enters publication only on its actual success branch. -/
theorem build_after_record_class (kind : QueryClass) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) (before : State n source P KemSK) :
    ((Completion.afterRecord credential writer control outcome).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  cases outcome with
  | none => exact isQueryBoundP_pure _ _ _
  | some result => cases result with
    | fail error => exact isQueryBoundP_pure _ _ _
    | div => exact isQueryBoundP_pure _ _ _
    | ok completed => cases completed with
      | Err previous => exact isQueryBoundP_pure _ _ _
      | Ok response =>
        simpa only [Completion.afterRecord, StateT.run_map, isQueryBoundP_map_iff] using
          build_publish_install_class kind credential writer control response before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_signing_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_signing_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_response_writer_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_response_writer_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publication_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publication_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_kernel_install_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_kernel_install_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_install_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_install_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_install_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_install_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publish_install_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publish_install_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_record_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_record_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_signing_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.response_hash_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampled_word_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publication_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_signing_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_response_writer_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_install_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_kernel_install_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publish_install_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publication_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_install_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_record_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publish_install_class]
