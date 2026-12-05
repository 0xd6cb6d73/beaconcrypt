-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld

/-! Actual initial-seal replies update only original counts, cache and markers. Every concrete query and the complete original first-record client retain the installed kernel fields, including arbitrary allocator/writer outcomes and the final reached platform commit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
open RawCtxSelectedMessageKey (Slot)
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response)
open RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate (Published)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}
variable {reference : Native n source P}

private theorem lifted (work : OracleComp ServiceSpec A) (before : State n source P KemSK)
    (held : SameKernels before.1.1 reference) (result : A × State n source P KemSK)
    (reached : result ∈ support ((StateT.lift work : ServiceM n source P KemSK A).run before)) :
    SameKernels result.2.1.1 reference := by
  simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨actual, _, same⟩ := reached
  subst result
  exact held

private theorem lifted_query (work : OracleComp ServiceSpec A) (seen : Bool)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (A × Bool) × State n source P KemSK)
    (reached : result ∈ support (((StateT.lift (StateT.lift work : ServiceM n source P KemSK A) :
      StateT Bool (ServiceM n source P KemSK) A).run seen).run before)) : SameKernels result.2.1.1 reference := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨actual, called, same⟩ := reached
  subst result
  obtain ⟨value, _, actualEq⟩ := called
  subst actual
  exact held

/-- The actual final platform rejoin and entered-only seal/write markers keep every installed kernel. -/
theorem finish_fields (actual : (Initial.Result K × (P × Bool)) × Bool)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference) :
    SameKernels (Initial.finishClient actual before).2.1.1 reference := by
  simp only [Initial.finishClient]
  split <;> split <;> exact held

/-- Every actual seal reply, including component refusal, supplies its own accounting and native kernel fields. -/
theorem account_fields (material : Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) (seen : Bool)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (Option CtxRomRecord × Bool) × State n source P KemSK)
    (reached : result ∈ support (((Initial.accountSeal material context work).run seen).run before)) :
    SameKernels result.2.1.1 reference := by
  rw [Initial.account_seal_run, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨reply, called, continued⟩ := reached
  have replyFloor := lifted _ before held reply called
  cases selected : reply.1 with
  | none =>
      simp only [selected, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact replyFloor
  | some record =>
      simp only [selected] at continued
      change result ∈ support (pure ((some record, true), recordKindState .hash false
        (recordKindState .seal false (replaceRecord (afterRecordSeal material context record
          reply.2.1.1.server.world.world) reply.2)))) at continued
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact replyFloor

/-- All literal initial-client query branches preserve the native kernel fields, with both actual seal constructors retained. -/
theorem query_fields (material : Slot) (context : CtxRecordContext) (query : Known.Spec.Domain) (seen : Bool)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (Known.Spec.Range query × Bool) × State n source P KemSK)
    (reached : result ∈ support (((Initial.queries material context query).run seen).run before)) :
    SameKernels result.2.1.1 reference := by
  cases query with
  | inl request =>
      cases request with
      | inl request =>
          cases request with
          | inl input => exact lifted_query _ seen before held result reached
          | inr request =>
              cases request with
              | inl input => exact lifted_query _ seen before held result reached
              | inr input => exact account_fields material context _ seen before held result reached
      | inr coin => exact lifted_query _ seen before held result reached
  | inr request =>
      rcases request with ⟨key, decode, request⟩
      cases request with
      | inl request =>
          cases request with
          | inl input => exact lifted_query _ seen before held result reached
          | inr request =>
              cases request with
              | inl input => exact lifted_query _ seen before held result reached
              | inr input => exact account_fields material context _ seen before held result reached
      | inr coin => exact lifted_query _ seen before held result reached

private theorem program_fields (material : Slot) (context : CtxRecordContext) (work : OracleComp Known.Spec A)
    (seen : Bool) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (A × Bool) × State n source P KemSK)
    (reached : result ∈ support (((simulateQ (Initial.queries material context) work).run seen).run before)) :
    SameKernels result.2.1.1 reference := by
  induction work using OracleComp.inductionOn generalizing seen before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1.1 middle.1.2 middle.2
        (query_fields material context query seen before held middle called) result continued

/-- The complete original initial-record client retains its actual allocator/writer poststates and supplies all query preservation facts internally. -/
theorem word_fields (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : Initial.Result K × State n source P KemSK)
    (reached : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    SameKernels result.2.1.1 reference := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact finish_fields actual.1 actual.2 (program_fields _ _ _ false before held actual called)

private theorem program_holds {J S B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT S (OracleComp ServiceSpec))) (holds : S → Prop)
    (step : ∀ query before, holds before → ∀ result ∈ support ((implementation query).run before), holds result.2)
    (work : OracleComp spec B) (before : S) (initial : holds before) (result : B × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact initial
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (step query before initial middle called) result continued


/-- The actual counted Word sampler retains every reached outcome while changing only primitive accounting. -/
theorem sampled_word (work : ProbComp A) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((sampledWord work).run before)) : SameKernels result.2.1.1 reference := by
  rw [sampledWord, world_work_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have same := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.sampled_tables work _ actual called
  simpa only [SameKernels, replaceRecord, kernel, same.1, same.2] using held

/-- Literal response hashing keeps its original precharge and the same optional stored Server. -/
theorem response_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((responseHash bytes).run before)) : SameKernels result.2.1.1 reference := by
  rw [responseHash, world_work_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have same := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.hash_tables bytes
    (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) actual called
  simpa only [SameKernels, replaceRecord, kernel, same.1, same.2, chargeKind] using held

/-- Every actual response-hash or credential-signing callback retains the kernel fields, including its returned-attempt journal. -/
theorem signing_fields (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK)
    (held : SameKernels before.1.1 reference) (result : RegistrationSigningShared.Spec.Range query × State n source P KemSK)
    (reached : result ∈ support ((signing credential query).run before)) : SameKernels result.2.1.1 reference := by
  cases query with
  | hash request => exact response_hash _ before held result reached
  | sign request payload digest =>
      simp only [signing, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨reply, called, stored, recorded, returned⟩ := reached
      have replyFloor := sampled_word _ before held reply called
      simp only [signingReceipt, StateT.run, support_pure, Set.mem_singleton_iff] at recorded
      subst stored
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      exact replyFloor

/-- The actual extracted response encoder supplies every original platform-writer callback fact internally. -/
theorem encode_fields (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (reached : result ∈ support ((encodeResponse writer view).run before)) : SameKernels result.2.1.1 reference := by
  unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith at reached
  apply program_holds _ (fun state : State n source P KemSK => SameKernels state.1.1 reference) ?_ _ before held result reached
  intro query state initial actual called
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform _ state initial actual called

/-- The complete original private publication controller supplies its concrete signing and encoder laws internally. -/
theorem publish_fields (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : Response K) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : RustM (core.result.Result (Published K (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Publication.publish credential writer pending).run before)) :
    SameKernels result.2.1.1 reference := by
  rw [← Publication.publish_fold] at reached
  apply program_holds _ (fun state : State n source P KemSK => SameKernels state.1.1 reference) ?_ _ before held result reached
  intro query state initial actual called
  cases query with
  | inl request => exact signing_fields credential request state initial actual called
  | inr view => exact encode_fields writer view state initial actual called


open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (RootKernel)

/-- The same supported initial-client result retains native tables and carries the entered root-aligned kernel on every successful response. -/
theorem word_root (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (handle : CellService.Handle) (direction : Direction) (aligned : RootKernel handle direction value.kernel)
    (before : State n source P KemSK) (result : Initial.Result Kernel × State n source P KemSK)
    (reached : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    SameKernels result.2.1.1 before.1.1 ∧ ∀ response, result.1 = some (ok (.Ok response)) →
      RootKernel handle direction response.kernel := by
  refine ⟨word_fields decode allocation writer value before ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ result reached, ?_⟩
  intro response successful
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.word_kernel
    decode allocation writer value before result reached response successful]
  exact aligned

/-- The same supported publication retains native tables and the exact entered response kernel on every successful encoded result. -/
theorem publish_root (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : Response Kernel) (handle : CellService.Handle) (direction : Direction)
    (aligned : RootKernel handle direction pending.kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (Published Kernel (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Publication.publish credential writer pending).run before)) :
    SameKernels result.2.1.1 before.1.1 ∧ ∀ publication, result.1 = ok (.Ok publication) →
      RootKernel handle direction publication.kernel := by
  refine ⟨publish_fields credential writer pending before ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ result reached, ?_⟩
  intro publication successful
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_kernel
    credential writer pending before result reached publication successful]
  exact aligned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.finish_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.finish_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.account_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.account_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.query_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.query_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.sampled_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.sampled_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.response_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.response_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.signing_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.signing_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.encode_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.encode_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_root


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.account_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_seal_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.query_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.account_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.finish_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.sampled_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.sampled_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.response_hash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.hash_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.signing_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.sampled_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.encode_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.signing_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.word_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.publish_fields]
