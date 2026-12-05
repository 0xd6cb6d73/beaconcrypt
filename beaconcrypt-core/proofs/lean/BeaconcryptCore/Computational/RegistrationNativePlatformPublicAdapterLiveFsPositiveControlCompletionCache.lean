-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSharedCache
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceFrames
/-! The actual already-entered from-AEAD suffix extends the shared Primitive cache on every outcome. Local callback frames retain all allocator/writer/primitive poststates; the H endpoint uses the same forward full-state source preimage under the chosen World. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationWorldAgreement (State)
section Source
variable {n : Nat} {E Auxiliary Platform Value Next ι KemSK Reader Response : Type} {base : OracleSpec ι}

private structure Relation (S : Type) where
  holds : S → S → Prop
  reflexive : ∀ state, holds state state
  transitive : ∀ first middle last, holds first middle → holds middle last → holds first last

private def Keeps {S : Type} (relation : Relation S)
    (work : StateT S (StateT Platform ProbComp) Value) : Prop :=
  ∀ before previous (result : Value × S) next,
    (result, next) ∈ support ((work.run before).run previous) → relation.holds before result.2

private theorem pure_keeps {S : Type} (relation : Relation S) (value : Value) :
    Keeps (Platform := Platform) relation (pure value : StateT S (StateT Platform ProbComp) Value) := by
  intro before previous result next supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at supported
  rw [congrArg Prod.snd supported.1]
  exact relation.reflexive _

private theorem bind_keeps {S : Type} (relation : Relation S)
    (work : StateT S (StateT Platform ProbComp) Value)
    (next : Value → StateT S (StateT Platform ProbComp) Next)
    (first : Keeps relation work) (rest : ∀ value, Keeps relation (next value)) : Keeps relation (work >>= next) := by
  intro before previous result platform supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨value, middle⟩, current⟩, reached, continued⟩ := supported
  exact relation.transitive before middle result.2
    (first before previous (value, middle) current reached) (rest value middle current result platform continued)

private theorem simulate_keeps {S I : Type} {spec : OracleSpec I} (relation : Relation S)
    (handler : QueryImpl spec (StateT S (StateT Platform ProbComp)))
    (queryKeeps : ∀ query, Keeps relation (handler query)) (work : OracleComp spec Value) :
    Keeps relation (simulateQ handler work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using pure_keeps relation value
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact bind_keeps relation _ _ (queryKeeps query) ih

private theorem with_keeps {S A : Type} (relation : Relation S) (head : RustM A)
    (next : A → StateT S (StateT Platform ProbComp) (RustM RegistrationServerRecordExecutor.Result)) (rest : ∀ value, Keeps relation (next value)) :
    Keeps relation (RegistrationNativePlatformServerRecord.continueWith head next) := by
  cases head with
  | ok value => exact rest value
  | fail error | div => exact pure_keeps relation _

private theorem result_keeps {S A : Type} (relation : Relation S)
    (head : RustM (core.result.Result A pqxdh.ServerState))
    (next : A → StateT S (StateT Platform ProbComp) (RustM RegistrationServerRecordExecutor.Result))
    (rest : ∀ value, Keeps relation (next value)) :
    Keeps relation (RegistrationNativePlatformServerRecord.continueResult head next) := by
  cases head with
  | fail error | div => exact pure_keeps relation _
  | ok result => cases result with
    | Err prior => exact pure_keeps relation _
    | Ok value => exact rest value

private def frame : Relation (State n Auxiliary) where
  holds before after := before.world.1.primitive.2 ≤ after.world.1.primitive.2 ∧ after.world.2 = before.world.2
  reflexive _ := ⟨le_refl _, rfl⟩
  transitive _ _ _ first second := ⟨first.1.trans second.1, second.2.trans first.2⟩

private theorem records_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (codec : Codec Reader Response) (query : RegistrationRecordPrimitives.Spec.Domain) :
    Keeps frame (RegistrationNativePlatformServerCompletion.records (n := n) (Auxiliary := Auxiliary) coins setup codec query) := by
  intro before previous result next supported
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ result previous next supported
  exact RegistrationNativeWorldStageCache.records setup codec (RegistrationRecordPrimitives.Spec.query query) before result
    (by simpa only [simulateQ_spec_query] using actual)

private theorem primitive_frame (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : State n Auxiliary)
    (result : RawCtxMixedOwner.NativeSpec.Range query × State n Auxiliary)
    (supported : result ∈ support ((RegistrationWorldRecords.record setup codec query).run before)) :
    frame.holds before result.2 := by
  simp only [RegistrationWorldRecords.record, StateT.run, support_map] at supported
  obtain ⟨inner, reached, equal⟩ := supported
  cases equal
  exact ⟨RegistrationWorldCache.primitive_cache setup codec query before.world.1.primitive inner reached, rfl⟩

variable [primitive : AdapterSealPrimitive.Operations]

private theorem aead_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (plaintext : Slice U8) (associated : Option (Slice U8)) (nonce : primitive.Nonce) (key : primitive.Key) :
    Keeps frame (RegistrationNativePlatformSourceSeal.aead (n := n) (Auxiliary := Auxiliary)
      coins setup codec view failure plaintext associated nonce key) := by
  intro before previous result next supported
  change (result, next) ∈ support
    ((fun inner => ((.ok (RegistrationNativePlatformSourceSeal.detached failure inner.1.1), inner.1.2), inner.2)) <$>
      (simulateQ coins ((RegistrationWorldRecords.record setup codec
        (.inr (.inl (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key)))).run before)).run previous) at supported
  rw [support_map] at supported
  obtain ⟨⟨inner, platform⟩, called, equal⟩ := supported
  have stateEq := congrArg (fun value => value.1.2) equal
  rw [← stateEq]
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ inner previous platform called
  exact primitive_frame setup codec _ before inner actual

private theorem query_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (query : (AdapterSealNative.Spec E).Domain) :
    Keeps frame (RegistrationNativePlatformSourceSeal.handler (n := n) (Auxiliary := Auxiliary)
      coins setup codec view failure allocation query) := by
  cases query with
  | aead plaintext associated nonce key => exact aead_keeps coins setup codec view failure plaintext associated nonce key
  | reserve bytes capacity =>
      intro before previous result next supported
      simp only [RegistrationNativePlatformSourceSeal.handler, StateT.run_lift] at supported
      simp only [bind_pure_comp, StateT.run_map, support_map] at supported
      obtain ⟨⟨reply, platform⟩, _allocated, equal⟩ := supported
      have stateEq := congrArg (fun value => value.1.2) equal
      rw [← stateEq]
      exact frame.reflexive _

private theorem sealing_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (request : record_effects.AeadSealRequest) :
    Keeps frame (RegistrationNativePlatformSourceSeal.sealing (n := n) (Auxiliary := Auxiliary)
      coins setup codec view failure allocation request) := by
  unfold RegistrationNativePlatformSourceSeal.sealing
  apply bind_keeps frame _ _ (simulate_keeps frame _ (query_keeps coins setup codec view failure allocation) _)
  intro result
  apply bind_keeps frame
  · intro before previous returned next supported
    simp only [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at supported
    rw [congrArg Prod.snd supported.1]
    exact ⟨le_refl _, rfl⟩
  · intro _
    exact pure_keeps frame _

omit primitive in
private theorem hash_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (erased transcript : commitment.CommitmentTranscript) :
    Keeps frame (RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := Auxiliary) coins setup codec erased transcript) := by
  unfold RegistrationNativePlatformSourceSeal.hash
  exact bind_keeps frame _ _ (records_keeps coins setup codec _) (fun _ => pure_keeps frame _)

omit primitive in
private theorem write_keeps (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (request : record_effects.RecordWriteRequest) :
    Keeps frame (RegistrationNativePlatformSourceBuild.write (n := n) helper request) := by
  intro before previous result next supported
  rw [RegistrationNativePlatformSourceBuild.write_joint, support_map] at supported
  obtain ⟨⟨reply, platform⟩, _written, equal⟩ := supported
  have stateEq := congrArg (fun value => value.1.2) equal
  rw [← stateEq]
  exact ⟨le_refl _, rfl⟩

omit primitive in
private theorem fromWrite_keeps {S : Type} (relation : Relation S)
    (write : record_effects.RecordWriteRequest → StateT S (StateT Platform ProbComp) (RustM (Option (Slice U8)))) (writeKeeps : ∀ request, Keeps relation (write request))
    (pending : registration.ServerRecordWrite) :
    Keeps relation (RegistrationNativePlatformServerRecord.fromWrite write pending) := by
  unfold RegistrationNativePlatformServerRecord.fromWrite
  apply with_keeps
  intro request
  exact bind_keeps relation _ _ (writeKeeps request) (fun _ => pure_keeps relation _)

omit primitive in
private theorem fromCommitment_keeps {S : Type} (relation : Relation S)
    (hash : commitment.CommitmentTranscript → StateT S (StateT Platform ProbComp) RegistrationNativePlatformCommitment.HashReply) (write : record_effects.RecordWriteRequest → StateT S (StateT Platform ProbComp) (RustM (Option (Slice U8))))
    (hashKeeps : ∀ transcript, Keeps relation (hash transcript)) (writeKeeps : ∀ request, Keeps relation (write request))
    (pending : registration.ServerRecordCommitment) :
    Keeps relation (RegistrationNativePlatformCommitment.fromCommitment hash write pending) := by
  rw [RegistrationNativePlatformCommitment.normalize]
  apply bind_keeps relation _ _ (hashKeeps _)
  intro result
  apply result_keeps
  intro next
  exact fromWrite_keeps relation write writeKeeps next

omit primitive in
private theorem fromAead_keeps {S : Type} (relation : Relation S)
    (sealing : record_effects.AeadSealRequest → StateT S (StateT Platform ProbComp) (RustM AdapterSealNative.Output))
    (hash : commitment.CommitmentTranscript → StateT S (StateT Platform ProbComp) RegistrationNativePlatformCommitment.HashReply) (write : record_effects.RecordWriteRequest → StateT S (StateT Platform ProbComp) (RustM (Option (Slice U8))))
    (sealKeeps : ∀ request, Keeps relation (sealing request))
    (hashKeeps : ∀ transcript, Keeps relation (hash transcript)) (writeKeeps : ∀ request, Keeps relation (write request))
    (pending : registration.ServerRecordAead) :
    Keeps relation (RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash write pending) := by
  unfold RegistrationNativePlatformSourceRecord.fromAeadWithHash
  apply with_keeps
  intro request
  apply bind_keeps relation _ _ (sealKeeps request)
  intro result
  apply result_keeps
  intro next
  exact fromCommitment_keeps relation hash write hashKeeps writeKeeps next

/-- The actual source from-AEAD record retains its complete entry shared cache on every primitive/allocation/writer outcome. -/
theorem source_aead_entry_cache
    (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (pending : registration.ServerRecordAead) (before : RegistrationServerRootCompiler.Local n) (previous : Platform)
    (result : RustM RegistrationServerRecordExecutor.Result × RegistrationServerRootCompiler.Local n) (next : Platform)
    (supported : (result, next) ∈ support (((RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup codec erased)
      (RegistrationNativePlatformSourceBuild.write helper) pending).run before).run previous)) :
    before.world.1.primitive.2 ≤ result.2.world.1.primitive.2 :=
  (fromAead_keeps frame _ _ _ (sealing_keeps coins setup codec view failure allocation)
    (hash_keeps coins setup codec erased) (write_keeps helper) pending before previous result next supported).1

/-- Publication and installation extend the cache from the same already-entered actual source AEAD state, including every refusal path. -/
theorem source_completion_entry_cache
    (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (control : pqxdh.ServerState) (pending : registration.ServerRecordAead)
    (before : RegistrationServerRootCompiler.Local n) (previous : Platform)
    (result : RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8)) × RegistrationServerRootCompiler.Local n)
    (next : Platform)
    (supported : (result, next) ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
      (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup codec erased)
      (RegistrationNativePlatformSourceBuild.write helper)
      (RegistrationNativePlatformServerCompletion.outgoing coins sign)
      (RegistrationNativePlatformServerCompletion.capability coins)
      (RegistrationNativePlatformSourceBuild.encode writer) control pending).run before).run previous)) :
    before.world.1.primitive.2 ≤ result.2.world.1.primitive.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨reply, middle⟩, current⟩, recorded, continued⟩ := supported
  have retained := source_aead_entry_cache coins setup codec view failure allocation erased helper
    pending before previous (reply, middle) current recorded
  cases reply with
  | fail error | div =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at continued
    cases continued
    exact retained
  | ok response => cases response with
    | Err prior =>
      simp only [RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at continued
      cases continued
      exact retained
    | Ok hashed =>
      exact retained.trans (RegistrationNativePlatformSourceFrames.afterRecord_cache coins sign writer
        control hashed middle current result next continued)

end Source

section H
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

/-- The same actual H from-AEAD suffix under any fixed World extends its entry shared cache, preserving the complete actual reply and reached state through the forward source law. -/
theorem completion_h_entry_shared_cache
    (setup : Setup base KemSK) (codec : Codec Reader Response) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 := by
  obtain ⟨actual, member, _reply, localEq, _platform⟩ := completion_local_support setup codec credential view failure
    allocation erased helper writer root world stop control pending before result supported
  have retained := source_completion_entry_cache RegistrationNativePlatformMldsaProgram.coins setup codec view failure
    allocation erased (RegistrationNativeMldsa.owned source credential) helper writer control
    (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root) pending)
    (projW setup.source root before).1.1.1.server.world (projW setup.source root before).1.1.2 actual.1 actual.2 member
  rw [localEq] at retained
  exact retained

end H
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_aead_entry_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_aead_entry_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_completion_entry_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_completion_entry_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_h_entry_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_h_entry_shared_cache
