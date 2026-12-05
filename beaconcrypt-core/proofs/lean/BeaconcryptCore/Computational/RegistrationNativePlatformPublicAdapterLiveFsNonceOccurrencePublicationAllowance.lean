-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceInitialSealCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildPublication

/-! Actual response publication submits no selected seal and preserves both physical record tables through the same signing, encoding and reached-state callbacks. The original accepted class bounds are translated by a literal predicate equality; no source, callback or whole-method certificate is added. Installation and total birth/lifetime accounting remain separate internal joins. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
  (classPredicate servicePredicate compiler_class_bound evaluate_class_bound build_publication_class
    build_publish_install_class build_after_record_class)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The selected-seal counter is literally the same predicate as the accepted selected-seal class. -/
theorem selected_seal_class_exact :
    (fun query => selectedSealQuery query = true) = classPredicate .seal := by
  funext query
  rcases query with query | known
  · rcases query with ((coin | (hash | input)) | raw) <;>
      simp only [selectedSealQuery, classPredicate, AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal, Bool.false_eq_true, eq_self]
  · simp only [selectedSealQuery, classPredicate, AdaptiveCtxDynamicKnownBounds.TargetClass, Bool.false_eq_true]

/-- Original full cell evaluation and indexed compilation retain an internally supplied syntactic seal-class bound. -/
theorem compiled_service_selected_class_bound {A : Type} (work : OracleComp ServiceSpec A)
    (bound : Nat) (bounded : work.IsQueryBoundP (servicePredicate .seal) bound) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal) work)).run counter).IsQueryBoundP (fun query => selectedSealQuery query = true) bound := by
  simpa only [← selected_seal_class_exact] using compiler_class_bound .seal _ bound
    (evaluate_class_bound .seal kdf world stop direction ordinal work bound bounded) counter

/-- The complete actual publication executes real signing and encoding with zero selected seals. -/
theorem compiled_publication_selected_seal_zero (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Publication.publish credential writer pending).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_service_selected_class_bound kdf world stop direction ordinal _ 0
    (build_publication_class credential writer .seal pending before) counter

/-- The same actual publication/install suffix retains zero selected-seal queries across every returned result. -/
theorem compiled_publish_install_selected_seal_zero (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Completion.publishInstall credential writer control response).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_service_selected_class_bound kdf world stop direction ordinal _ 0
    (build_publish_install_class .seal credential writer control response before) counter

/-- The original post-record branch adds no selected seal, including every refusal and failure result. -/
theorem compiled_after_record_selected_seal_zero (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Completion.afterRecord credential writer control outcome).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_service_selected_class_bound kdf world stop direction ordinal _ 0
    (build_after_record_class .seal credential writer control outcome before) counter

private theorem publication_service_physical_frame {I : Type} {Spec : OracleSpec I} {A : Type}
    (implementation : QueryImpl Spec (ServiceM n source P KemSK))
    (frame : ∀ query before result, result ∈ support ((implementation query).run before) →
      physicalTables result.2 = physicalTables before)
    (work : OracleComp Spec A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    physicalTables result.2 = physicalTables before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact (ih reply reached result continued).trans (frame query before (reply, reached) queried)

private theorem publication_platform_physical_frame {A : Type} (work : StateT P ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [platformWork, nativeWork, StateT.run, support_map] at supported
  obtain ⟨actual, ⟨native, _, rfl⟩, rfl⟩ := supported
  rfl

private theorem publication_sampled_physical_frame {A : Type} (work : ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((sampledWord work).run before)) :
    physicalTables result.2 = physicalTables before := by
  apply physical_world_frame (sampled work) before _ result supported
  intro actual supported
  simp only [sampled, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  rfl

private theorem publication_hash_physical_frame (bytes : Pqxdh.Bytes)
    (before : State n source P KemSK) (result : CtxRomAuth.CtxDigest × State n source P KemSK)
    (supported : result ∈ support ((responseHash bytes).run before)) :
    physicalTables result.2 = physicalTables before := by
  apply physical_world_frame (effects (.inr (.hash bytes))) before _ result supported
  intro actual supported
  simp only [effects, capability, publicHash, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  rfl

/-- Actual signing preserves both physical tables while retaining its real hash, sample and chronological receipt. -/
theorem signing_physical_frame (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK)
    (result : RegistrationSigningShared.Spec.Range query × State n source P KemSK)
    (supported : result ∈ support ((signing credential query).run before)) :
    physicalTables result.2 = physicalTables before := by
  cases query with
  | hash request => exact publication_hash_physical_frame _ before result supported
  | sign request payload digest =>
    simp only [signing, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [signingReceipt, StateT.run, support_pure, Set.mem_singleton_iff] at continued
    obtain ⟨_, rfl, continued⟩ := continued
    change result ∈ support (pure (actual.1, signingState
      ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)) at continued
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact publication_sampled_physical_frame _ before actual queried

/-- The extracted encoder retains every actual platform result and the same physical tables. -/
theorem response_encoder_physical_frame
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support ((encodeResponse writer view).run before)) :
    physicalTables result.2 = physicalTables before := by
  unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith at supported
  exact publication_service_physical_frame _
    (fun query entering returned queried => publication_platform_physical_frame (writer query) entering returned queried)
    _ before result supported

/-- The same full actual publication result retains both physical record tables through its closed callbacks. -/
theorem publication_physical_frame (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Publication.publish credential writer pending).run before)) :
    physicalTables result.2 = physicalTables before := by
  rw [← Publication.publish_fold] at supported
  apply publication_service_physical_frame _ _ _ before result supported
  intro query entering returned queried
  cases query with
  | inl query => exact signing_physical_frame credential query entering returned queried
  | inr view => exact response_encoder_physical_frame writer view entering returned queried

/-- Compiled publication keeps its whole result and physical tables, projecting only the separate allocation counter for support. -/
theorem compiled_publication_physical_frame (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (counter : Nat)
    (result : (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Publication.publish credential writer pending).run before))).run counter)) :
    physicalTables result.1.2 = physicalTables before :=
  publication_physical_frame credential writer pending before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- Actual publication retains its entire entering physical allowance on the SAME compiled result. -/
theorem compiled_publication_allowance (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (counter : Nat)
    (result : (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Publication.publish credential writer pending).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world = recordAllowance direction ordinal before.1.1.server.world.world := by
  have frame := compiled_publication_physical_frame kdf world stop direction ordinal credential writer pending before counter result supported
  exact record_allowance_frame direction ordinal before.1.1.server.world.world result.1.2.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_seal_class_exact' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_seal_class_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publish_install_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publish_install_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_after_record_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_after_record_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_seal_class_exact excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.selected_seal_class_exact, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.compiler_class_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.evaluate_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publication_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publish_install_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_publish_install_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_after_record_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_record_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.signing_physical_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.response_encoder_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publication_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_frame]
