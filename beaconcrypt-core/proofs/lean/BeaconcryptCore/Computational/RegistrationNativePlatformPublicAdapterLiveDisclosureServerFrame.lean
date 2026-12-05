-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformCtxCompletionProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService
/-! Actual first-record and response-publication source programs preserve the complete Server store until installation. Hashes, primitive counters, allocation/writing, signature receipts and platform effects remain literal. The separate install continuation is not covered by this preservation statement. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationWorldAgreement (State)
variable {n : Nat} {E Auxiliary Platform Value Next I KemSK Reader Response : Type} {base : OracleSpec I}
def fields (before : State n Auxiliary) := before.world.1.server
def Keeps (work : StateT (State n Auxiliary) (StateT Platform ProbComp) Value) : Prop :=
  ∀ before previous result next, (result, next) ∈ support ((work.run before).run previous) → fields result.2 = fields before
private theorem pure_keeps (value : Value) : Keeps (pure value : StateT (State n Auxiliary) (StateT Platform ProbComp) Value) := by
  intro before previous result next supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at supported
  rw [congrArg Prod.snd supported.1]
private theorem bind_keeps (work : StateT (State n Auxiliary) (StateT Platform ProbComp) Value)
    (next : Value → StateT (State n Auxiliary) (StateT Platform ProbComp) Next)
    (first : Keeps work) (rest : ∀ value, Keeps (next value)) : Keeps (work >>= next) := by
  intro before previous result platform supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨value, middle⟩, current⟩, reached, continued⟩ := supported
  exact (rest value middle current result platform continued).trans (first before previous (value, middle) current reached)
private theorem simulate_keeps {J : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT (State n Auxiliary) (StateT Platform ProbComp)))
    (allowed : ∀ query, Keeps (implementation query)) (work : OracleComp spec Value) : Keeps (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_keeps value
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_keeps _ _ (allowed query) ih
private theorem shared_native (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : MldsaSharedNative.Spec.Domain) (before : State n Auxiliary)
    (result : MldsaSharedNative.Spec.Range query × State n Auxiliary)
    (supported : result ∈ support ((RegistrationWorldRecords.shared setup codec query).run before)) : fields result.2 = fields before := by
  cases query with
  | inl query =>
      simp only [RegistrationWorldRecords.shared, StateT.run, support_map] at supported
      obtain ⟨inner, called, same⟩ := supported
      cases same
      exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.world.1
        (.inr (.hash query.2)) trivial before.world.1 inner
        ⟨rfl, fun _ _ _ present => present⟩ called).1
  | inr query =>
      simp only [RegistrationWorldRecords.shared, RegistrationWorldRecords.record, StateT.run, support_map] at supported
      obtain ⟨inner, _called, same⟩ := supported
      cases same
      rfl
private theorem shared_program (setup : Setup base KemSK) (codec : Codec Reader Response)
    (work : OracleComp MldsaSharedNative.Spec Value) (before : State n Auxiliary) (result : Value × State n Auxiliary)
    (supported : result ∈ support ((simulateQ (RegistrationWorldRecords.shared setup codec) work).run before)) : fields result.2 = fields before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      rfl
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨middle, reached, continued⟩ := supported
      exact (ih middle.1 middle.2 result continued).trans (shared_native setup codec query before middle reached)
/-- Every actual first-record primitive retains the complete current Server store. -/
theorem records (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (query : RegistrationRecordPrimitives.Spec.Domain) :
    Keeps (RegistrationNativePlatformServerCompletion.records (n := n) (Auxiliary := Auxiliary) coins setup codec query) := by
  intro before previous result next supported
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ result previous next supported
  simp only [RegistrationWorldRecords.handler, StateT.run, support_map] at actual
  obtain ⟨inner, called, same⟩ := actual
  cases same
  exact shared_program setup codec (RegistrationRecordPrimitives.callbacks setup.source query) before inner called
variable [primitive : AdapterSealPrimitive.Operations]
private theorem aead_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (plaintext : Slice U8) (associated : Option (Slice U8)) (nonce : primitive.Nonce) (key : primitive.Key) :
    Keeps (RegistrationNativePlatformSourceSeal.aead (n := n) (Auxiliary := Auxiliary) coins setup codec view failure plaintext associated nonce key) := by
  intro before previous result next supported
  change (result, next) ∈ support
    ((fun inner => ((.ok (RegistrationNativePlatformSourceSeal.detached failure inner.1.1), inner.1.2), inner.2)) <$>
      (simulateQ coins ((RegistrationWorldRecords.record setup codec
        (.inr (.inl (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key)))).run before)).run previous) at supported
  rw [support_map] at supported
  obtain ⟨⟨inner, platform⟩, called, same⟩ := supported
  have stateEq := congrArg (fun value => value.1.2) same
  rw [← stateEq]
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ inner previous platform called
  simp only [RegistrationWorldRecords.record, StateT.run, support_map] at actual
  obtain ⟨effect, _reached, same⟩ := actual
  cases same
  rfl
private theorem seal_query (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp)) (query : (AdapterSealNative.Spec E).Domain) :
    Keeps (RegistrationNativePlatformSourceSeal.handler (n := n) (Auxiliary := Auxiliary) coins setup codec view failure allocation query) := by
  cases query with
  | aead plaintext associated nonce key => exact aead_keeps coins setup codec view failure plaintext associated nonce key
  | reserve bytes capacity =>
      intro before previous result next supported
      simp only [RegistrationNativePlatformSourceSeal.handler, StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
      obtain ⟨⟨reply, platform⟩, _called, same⟩ := supported
      have stateEq := congrArg (fun value => value.1.2) same
      rw [← stateEq]
/-- Actual prefix allocation and AEAD outcomes preserve the complete current Server store. -/
theorem sealing (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp)) (request : record_effects.AeadSealRequest) :
    Keeps (RegistrationNativePlatformSourceSeal.sealing (n := n) (Auxiliary := Auxiliary) coins setup codec view failure allocation request) := by
  unfold RegistrationNativePlatformSourceSeal.sealing
  apply bind_keeps _ _ (simulate_keeps _ (seal_query coins setup codec view failure allocation) _)
  intro result
  apply bind_keeps
  · intro before previous returned next supported
    simp only [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at supported
    rw [congrArg Prod.snd supported.1]
    rfl
  · intro _
    exact pure_keeps _
omit primitive in
private theorem hash_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (erased transcript : commitment.CommitmentTranscript) :
    Keeps (RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := Auxiliary) coins setup codec erased transcript) := by
  unfold RegistrationNativePlatformSourceSeal.hash
  exact bind_keeps _ _ (records coins setup codec _) (fun _ => pure_keeps _)
omit primitive in
private theorem write_keeps (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (request : record_effects.RecordWriteRequest) : Keeps (RegistrationNativePlatformSourceBuild.write (n := n) helper request) := by
  intro before previous result next supported
  rw [RegistrationNativePlatformSourceBuild.write_joint, support_map] at supported
  obtain ⟨⟨reply, platform⟩, _called, same⟩ := supported
  have stateEq := congrArg (fun value => value.1.2) same
  rw [← stateEq]
  rfl
omit primitive in
private theorem outgoing_native (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (query : RegistrationSigningShared.Spec.Domain) (before : RegistrationWorldSigning.State n)
    (result : RegistrationSigningShared.Spec.Range query × RegistrationWorldSigning.State n)
    (supported : result ∈ support ((RegistrationWorldSigning.outgoing sign query).run before)) :
    result.2.1.server = before.1.server := by
  cases query with
  | hash request =>
    simp only [RegistrationWorldSigning.outgoing, StateT.run, support_map] at supported
    obtain ⟨inner, called, same⟩ := supported
    cases same
    exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.1
      (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) trivial before.1 inner
      ⟨rfl, fun _ _ _ present => present⟩ called).1
  | sign request payload digest =>
    simp only [RegistrationWorldSigning.outgoing, StateT.run, support_map] at supported
    obtain ⟨inner, called, same⟩ := supported
    cases same
    exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.sampled before.1 (sign request)
      before.1 inner ⟨rfl, fun _ _ _ present => present⟩ called).1
omit primitive in
private theorem outgoing_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply) (query : RegistrationSigningShared.Spec.Domain) :
    Keeps (RegistrationNativePlatformServerCompletion.outgoing (n := n) (Auxiliary := Auxiliary) coins sign query) := by
  intro before previous result next supported
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ result previous next supported
  simp only [RegistrationNativePlatformServerCompletion.nativeOutgoing, StateT.run, support_map] at actual
  obtain ⟨inner, called, same⟩ := actual
  cases same
  exact outgoing_native sign query before.world inner called
omit primitive in
private theorem encode_keeps (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (view : registration.SignedResponseView) : Keeps (RegistrationNativePlatformSourceBuild.encode (n := n) writer view) := by
  intro before previous result next supported
  rw [RegistrationNativePlatformSourceBuild.encode_run, StateT.run_map, support_map] at supported
  obtain ⟨⟨reply, platform⟩, _called, same⟩ := supported
  have stateEq := congrArg (fun value => value.1.2) same
  rw [← stateEq]

private inductive RecordRequest where
  | records (query : RegistrationRecordPrimitives.Spec.Domain)
  | seal (query : record_effects.AeadSealRequest)
  | hash (query : commitment.CommitmentTranscript)
  | write (query : record_effects.RecordWriteRequest)
private def RecordReply : RecordRequest → Type
  | .records query => RegistrationRecordPrimitives.Spec.Range query
  | .seal _ => RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))
  | .hash _ => RegistrationNativePlatformCommitment.HashReply
  | .write _ => RustM (core.option.Option (Slice U8))
private abbrev RecordSpec : OracleSpec RecordRequest := RecordReply
private def recordProgram (pending : registration.ServerInitialKdf) : OracleComp RecordSpec (RustM RegistrationServerRecordExecutor.Result) :=
  RegistrationNativePlatformSourceRecord.fromInitialWithHash
    (fun query => RecordSpec.query (.records query)) (fun query => RecordSpec.query (.seal query))
    (fun query => RecordSpec.query (.hash query)) (fun query => RecordSpec.query (.write query)) pending
private abbrev EncodeSpec := registration.SignedResponseView →ₒ RustM (core.option.Option (alloc.vec.Vec U8))
private abbrev PublicationSpec := RegistrationSigningShared.Spec + EncodeSpec
private def publicationProgram (pending : registration.ServerResponseHash) :
    OracleComp PublicationSpec (RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :=
  RegistrationNativePlatformServerPublication.program (fun query => PublicationSpec.query (.inl query))
    (fun query => PublicationSpec.query (.inr query)) pending

/-- The complete actual first record preserves every prior Server peer and all Server metadata across all source outcomes. -/
theorem record (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp)) (pending : registration.ServerInitialKdf) :
    Keeps (RegistrationNativePlatformSourceRecord.fromInitialWithHash
      (RegistrationNativePlatformServerCompletion.records (n := n) coins setup codec)
      (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup codec erased)
      (RegistrationNativePlatformSourceBuild.write helper) pending) := by
  let impl : QueryImpl RecordSpec (StateT (RegistrationServerRootCompiler.Local n) (StateT Platform ProbComp))
    | .records query => RegistrationNativePlatformServerCompletion.records coins setup codec query
    | .seal query => RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation query
    | .hash query => RegistrationNativePlatformSourceSeal.hash coins setup codec erased query
    | .write query => RegistrationNativePlatformSourceBuild.write helper query
  have frame := simulate_keeps impl (fun query => by cases query with
    | records query => exact records coins setup codec query
    | «seal» query => exact sealing coins setup codec view failure allocation query
    | hash query => exact hash_keeps coins setup codec erased query
    | write query => exact write_keeps helper query) (recordProgram pending)
  have transport := RegistrationNativePlatformSourceRecord.fromInitialWithHash_map (simulateQ_isMonadHom impl)
    (fun query => RecordSpec.query (.records query)) (fun query => RecordSpec.query (.seal query))
    (fun query => RecordSpec.query (.hash query)) (fun query => RecordSpec.query (.write query)) pending
  simp only [simulateQ_spec_query, impl] at transport
  rw [← transport]
  exact frame

omit primitive in
/-- The complete actual response hash, owned signing and dynamic publication writer preserve the Server until its separate install continuation. -/
theorem publication (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (pending : registration.ServerResponseHash) :
    Keeps (RegistrationNativePlatformServerPublication.program
      (RegistrationNativePlatformServerCompletion.outgoing (n := n) coins sign)
      (RegistrationNativePlatformSourceBuild.encode writer) pending) := by
  let impl : QueryImpl PublicationSpec (StateT (RegistrationServerRootCompiler.Local n) (StateT Platform ProbComp))
    | .inl query => RegistrationNativePlatformServerCompletion.outgoing coins sign query
    | .inr query => RegistrationNativePlatformSourceBuild.encode writer query
  have frame := simulate_keeps impl (fun query => by cases query with
    | inl query => exact outgoing_keeps coins sign query
    | inr query => exact encode_keeps writer query) (publicationProgram pending)
  have transport := RegistrationNativePlatformServerPublication.program_interpret impl
    (fun query => PublicationSpec.query (.inl query)) (fun query => PublicationSpec.query (.inr query)) pending
  simp only [simulateQ_spec_query, impl] at transport
  rw [← transport]
  exact frame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication
