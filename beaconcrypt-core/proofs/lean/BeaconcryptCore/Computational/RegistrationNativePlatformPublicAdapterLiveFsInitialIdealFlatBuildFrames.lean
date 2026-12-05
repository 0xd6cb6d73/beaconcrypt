-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves

/-! The body of a Server Build never appends to the produced-frame journal. The journal is the list of produced frames in the record world of the Word; only the record send and receive commands append to it. The root schedule only records markers and reads one cell, the first-record client seals, accounts the returned record and writes it through the platform, publication signs, hashes and encodes, and installation installs the Server kernel. Each of these keeps the journal on every supported result, including every refusal and failure branch, so the complete Build body keeps it as well. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}

/-- The produced-frame journal of a complete Word state. -/
def producedOf (state : State n source P KemSK) :
    List (PqxdhDeploymentInterface.FrameTag × PqxdhDeploymentNative.Frame) :=
  state.1.1.server.world.world.produced

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.producedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.producedOf

/-- World work that keeps the journal of its record world keeps the journal of the Word. -/
theorem world_produced (work : StateT (RecordState n) (OracleComp ServiceSpec) A) (before : State n source P KemSK)
    (frame : ∀ actual, actual ∈ support (work.run before.1.1.server.world.world) →
      actual.2.produced = producedOf before)
    (result : A × State n source P KemSK) (supported : result ∈ support ((worldWork work).run before)) :
    producedOf result.2 = producedOf before := by
  rw [world_work_run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact frame actual reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.world_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.world_produced

private theorem account_produced (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) (seen : Bool)
    (before : State n source P KemSK) (result : (Option CtxRomRecord × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.accountSeal material context work).run seen).run before)) :
    producedOf result.2 = producedOf before := by
  simp only [Initial.accountSeal, StateT.run_bind, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at queried
  obtain ⟨lifted, queried, rfl⟩ := queried
  obtain ⟨reply, _, rfl⟩ := queried
  cases reply with
  | none => subst result; rfl
  | some record =>
    simp only [worldWork, StateT.run] at continued
    subst result
    rfl

private theorem lift_produced {B : Type} (work : OracleComp ServiceSpec B) (seen : Bool)
    (before : State n source P KemSK) (result : (B × Bool) × State n source P KemSK)
    (supported : result ∈ support (((StateT.lift (StateT.lift work : ServiceM n source P KemSK B) :
      Initial.QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) B).run seen).run before)) :
    producedOf result.2 = producedOf before := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, ⟨reply, _, rfl⟩, rfl⟩ := supported
  rfl

private theorem initial_query_produced (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (query : Known.Spec.Domain) (seen : Bool) (before : State n source P KemSK)
    (result : (Known.Spec.Range query × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.queries material context query).run seen).run before)) :
    producedOf result.2 = producedOf before := by
  rcases query with query | ⟨key, decode, query⟩
  · rcases query with ((coin | (hash | input)) | raw)
    · exact lift_produced _ seen before result supported
    · exact lift_produced _ seen before result supported
    · exact account_produced material context _ seen before result supported
    · exact lift_produced _ seen before result supported
  · rcases query with ((coin | (hash | input)) | raw)
    · exact lift_produced _ seen before result supported
    · exact lift_produced _ seen before result supported
    · exact account_produced material context _ seen before result supported
    · exact lift_produced _ seen before result supported

private theorem initial_program_produced {B : Type}
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec B) (seen : Bool) (before : State n source P KemSK)
    (result : (B × Bool) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Initial.queries material context) work).run seen).run before)) :
    producedOf result.2 = producedOf before := by
  induction work using OracleComp.inductionOn generalizing seen before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, nextSeen⟩, reached⟩, queried, continued⟩ := supported
    exact (ih reply nextSeen reached result continued).trans
      (initial_query_produced material context query seen before ((reply, nextSeen), reached) queried)

/-- The first-record client keeps the journal through allocation, sealing, writing and bookkeeping. -/
theorem initial_client_produced (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (before : State n source P KemSK) (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    producedOf result.2 = producedOf before := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame := initial_program_produced value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _ false before actual queried
  have finished : producedOf (Initial.finishClient actual.1 actual.2).2 = producedOf actual.2 := by
    unfold Initial.finishClient
    split <;> split <;> rfl
  exact finished.trans frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.initial_client_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.initial_client_produced

private theorem handler_produced {I : Type} {spec : OracleSpec I} {B : Type}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (frame : ∀ query before result, result ∈ support ((implementation query).run before) →
      producedOf result.2 = producedOf before)
    (work : OracleComp spec B) (before : State n source P KemSK) (result : B × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    producedOf result.2 = producedOf before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact (ih reply reached result continued).trans (frame query before (reply, reached) queried)

/-- Platform work keeps the journal. -/
theorem platform_produced {B : Type} (work : StateT P ProbComp B) (before : State n source P KemSK)
    (result : B × State n source P KemSK) (supported : result ∈ support ((platformWork work).run before)) :
    producedOf result.2 = producedOf before := by
  simp only [platformWork, nativeWork, StateT.run, support_map] at supported
  obtain ⟨actual, ⟨native, _, rfl⟩, rfl⟩ := supported
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.platform_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.platform_produced

private theorem sampled_produced {B : Type} (work : ProbComp B) (before : State n source P KemSK)
    (result : B × State n source P KemSK) (supported : result ∈ support ((sampledWord work).run before)) :
    producedOf result.2 = producedOf before := by
  apply world_produced (sampled work) before _ result supported
  intro actual supported
  simp only [sampled, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  rfl

/-- The response hash keeps the journal. -/
theorem response_hash_produced (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : CtxDigest × State n source P KemSK) (supported : result ∈ support ((responseHash bytes).run before)) :
    producedOf result.2 = producedOf before := by
  apply world_produced (effects (.inr (.hash bytes))) before _ result supported
  intro actual supported
  simp only [effects, capability, publicHash, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.response_hash_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.response_hash_produced

private theorem signing_produced (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK)
    (result : RegistrationSigningShared.Spec.Range query × State n source P KemSK)
    (supported : result ∈ support ((signing credential query).run before)) :
    producedOf result.2 = producedOf before := by
  cases query with
  | hash request => exact response_hash_produced _ before result supported
  | sign request payload digest =>
    simp only [signing, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    simp only [signingReceipt, StateT.run, support_pure, Set.mem_singleton_iff] at continued
    obtain ⟨_, rfl, continued⟩ := continued
    change result ∈ support (pure (actual.1, signingState
      ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)) at continued
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact sampled_produced _ before actual queried

/-- Publication keeps the journal through signing, hashing and encoding. -/
theorem publication_produced (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Publication.publish credential writer pending).run before)) :
    producedOf result.2 = producedOf before := by
  rw [← Publication.publish_fold] at supported
  apply handler_produced _ _ _ before result supported
  intro query entering returned queried
  cases query with
  | inl query => exact signing_produced credential query entering returned queried
  | inr view =>
    change returned ∈ support ((encodeResponse writer view).run entering) at queried
    unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith at queried
    exact handler_produced _
      (fun query entering returned queried => platform_produced (writer query) entering returned queried)
      _ entering returned queried

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.publication_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.publication_produced

private theorem pure_produced {B : Type} (value : B) (before : State n source P KemSK)
    (result : B × State n source P KemSK)
    (supported : result ∈ support (pure (value, before) : OracleComp ServiceSpec _)) :
    producedOf result.2 = producedOf before := by
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

/-- Installation installs the Server kernel and keeps the journal on every outcome. -/
theorem installation_produced {Encoded : Type} (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Installation.after control outcome).run before)) :
    producedOf result.2 = producedOf before := by
  unfold Installation.after RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after at supported
  split at supported <;> try exact pure_produced _ before result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program] at supported
  split at supported <;> try exact pure_produced _ before result supported
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  apply world_produced _ before _ actual queried
  intro installed held
  simp only [StateT.run, support_pure, Set.mem_singleton_iff] at held
  subst installed
  unfold installServerKernel
  dsimp only
  split <;> (try split) <;> rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.installation_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.installation_produced

/-- The suffix after the first record keeps the journal on every outcome. -/
theorem after_record_produced (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK)
    (supported : result ∈ support ((Completion.afterRecord credential writer control outcome).run before)) :
    producedOf result.2 = producedOf before := by
  simp only [Completion.afterRecord] at supported
  split at supported <;> try exact pure_produced _ before result supported
  simp only [StateT.run_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  simp only [Completion.publishInstall, StateT.run_bind, mem_support_bind_iff] at actualSupported
  obtain ⟨⟨published, reached⟩, queried, continued⟩ := actualSupported
  exact (installation_produced control published reached actual continued).trans
    (publication_produced credential writer _ before (published, reached) queried)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.after_record_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.after_record_produced

private theorem schedule_bind_apply {X Y S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem schedule_run (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (request : InitialSpec.Domain)
    (before : State n source P KemSK) :
    ((serverSchedule kdf request).run before) =
      (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before))) <$>
      simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1)) := by
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, schedule_bind_apply,
    pure_bind, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

/-- The Server birth schedule keeps the journal. -/
theorem schedule_produced (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (request : InitialSpec.Domain)
    (before : State n source P KemSK) (result : InitialSpec.Range request × State n source P KemSK)
    (supported : result ∈ support ((serverSchedule kdf request).run before)) :
    producedOf result.2 = producedOf before := by
  rw [schedule_run, support_map] at supported
  obtain ⟨born, _, rfl⟩ := supported
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.schedule_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.schedule_produced

/-- The complete Build body keeps the journal on every outcome. -/
theorem service_produced (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK)
    (supported : result ∈ support
      ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before)) :
    producedOf result.2 = producedOf before := by
  simp only [Build.service, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, reached⟩, queried, continued⟩ := supported
  have first := schedule_produced kdf (reference, initial) before (outcome, reached) queried
  cases outcome with
  | fail error =>
    change result ∈ support (pure (some (.fail error), reached)) at continued
    exact (pure_produced _ reached result continued).trans first
  | div =>
    change result ∈ support (pure (some .div, reached)) at continued
    exact (pure_produced _ reached result continued).trans first
  | ok outcome => cases outcome with
    | Err previous =>
      change result ∈ support (pure (some (.ok (.Err previous)), reached)) at continued
      exact (pure_produced _ reached result continued).trans first
    | Ok pending =>
      change result ∈ support
        ((Completion.fromInitial decode allocation recordWriter credential writer control pending).run reached) at continued
      simp only [Completion.fromInitial, StateT.run_bind, mem_support_bind_iff] at continued
      obtain ⟨recorded, recordedSupported, rest⟩ := continued
      exact ((after_record_produced credential writer control recorded.1 recorded.2 result rest).trans
        (initial_client_produced decode allocation recordWriter pending reached recorded recordedSupported)).trans first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.service_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames.service_produced

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildFrames
