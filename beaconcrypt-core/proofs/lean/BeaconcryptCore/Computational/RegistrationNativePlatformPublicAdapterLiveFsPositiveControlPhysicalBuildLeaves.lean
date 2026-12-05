-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalServer
/-! The actual first-record leaves preserve the entire physical owner roster while retaining their real primitive cache, platform, counters, signing history and installation effects. All adaptive handler conditions are supplied internally on the original programs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B : Type}

private def RosterKeeps (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A) : Prop :=
  ∀ before result, result ∈ support (work.run before) → physicalRosterH result.2 = physicalRosterH before

private theorem keeps_pure (value : A) : RosterKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) (pure value) := by
  intro before result supported
  exact congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

private theorem keeps_bind (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (next : A → HM B) (first : RosterKeeps work) (rest : ∀ value, RosterKeeps (next value)) :
    RosterKeeps (work >>= next) := by
  intro before result supported
  rw [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, continued⟩ := supported
  exact (rest actual.1 actual.2 result continued).trans (first before actual called)

private theorem keeps_map (finish : A → B)
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A) (frame : RosterKeeps work) :
    RosterKeeps (finish <$> work) := by
  intro before result supported
  rw [StateT.run_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => physicalRosterH point.2) same).trans (frame before actual called)

private theorem keeps_simulate {J : Type} {spec : OracleSpec J}
    (handler : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query, RosterKeeps (handler query)) (work : OracleComp spec A) :
    RosterKeeps (simulateQ handler work) := by
  intro before result supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query handler
    (fun state => physicalRosterH state = physicalRosterH before)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

private theorem keeps_platform (work : StateT P ProbComp A) :
    RosterKeeps (platformWorkH (n := n) (source := source) (KemSK := KemSK) work) := by
  intro before result supported
  simp only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

private theorem keeps_record_kind (kind : RegistrationWorldAgreement.RecordCall) (charged : Bool) :
    RosterKeeps (recordKindH (n := n) (source := source) (P := P) (KemSK := KemSK) kind charged) := by
  intro before result supported
  simp only [recordKindH, nativeWorkH, StateT.run, map_pure] at supported
  exact (congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)).trans rfl

private theorem keeps_hash (bytes : Pqxdh.Bytes) :
    RosterKeeps (worldWorkH (n := n) (source := source) (P := P) (KemSK := KemSK) (effectsH (.inr (.hash bytes)))) := by
  intro before result supported
  simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  simp only [effectsH, capabilityH, StateT.run, bind_pure_comp, sampledH, Functor.map_map, support_map] at called
  obtain ⟨sampled, _drawn, rfl⟩ := called
  rfl

private theorem keeps_sampled (work : ProbComp A) :
    RosterKeeps (worldWorkH (n := n) (source := source) (P := P) (KemSK := KemSK) (sampledH work)) := by
  intro before result supported
  simp only [worldWorkH, nativeWorkH, sampledH, StateT.run, Functor.map_map, bind_pure_comp, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

variable {E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- Actual counted native record primitives preserve the physical roster and retain their complete primitive/cache poststate. -/
theorem build_primitive_physical_roster (query : RawCtxMixedOwner.NativeSpec.Domain)
    (before : StateH n source P KemSK) (result : RawCtxMixedOwner.NativeSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveH setup codec query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [primitiveH, worldWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

/-- Actual shared hash and native leaves preserve the physical roster without freezing their shared-cache or native effects. -/
theorem build_shared_physical_roster (query : MldsaSharedNative.Spec.Domain)
    (before : StateH n source P KemSK) (result : MldsaSharedNative.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((sharedH setup codec query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  cases query with
  | inl hash => exact keeps_hash hash.2 before result supported
  | inr native => exact build_primitive_physical_roster setup codec native before result supported

/-- Every actual record callback retains its same physical roster after the original post-reply marker and adaptive shared program. -/
theorem build_record_physical_roster (query : RegistrationRecordPrimitives.Spec.Domain)
    (before : StateH n source P KemSK) (result : RegistrationRecordPrimitives.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((recordCallbacksH setup codec query).run before)) :
    physicalRosterH result.2 = physicalRosterH before :=
  keeps_bind _ _ (keeps_simulate _ (build_shared_physical_roster setup codec) _)
    (fun _ => keeps_bind _ _ (keeps_record_kind _ _) (fun _ => keeps_pure _)) before result supported

section Seal
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
attribute [local irreducible] AdapterSealNative.execute

/-- The actual allocation and AEAD leaves retain the whole physical roster through every refusal and reached platform/native result. -/
theorem build_seal_handler_physical_roster (query : (AdapterSealNative.Spec E).Domain)
    (before : StateH n source P KemSK) (result : (AdapterSealNative.Spec E).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((sealHandlerH setup codec view failure allocation query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  cases query with
  | reserve old capacity => exact keeps_platform _ before result supported
  | aead plaintext associated nonce key =>
    exact keeps_bind _ _ (build_primitive_physical_roster setup codec _) (fun _ => keeps_pure _) before result supported

/-- The original complete extracted sealing executor and its real seal marker preserve the same full physical roster. -/
theorem build_sealing_physical_roster (request : record_effects.AeadSealRequest)
    (before : StateH n source P KemSK) (result : RustM AdapterSealNative.Output × StateH n source P KemSK)
    (supported : result ∈ support ((sealingH setup codec view failure allocation request).run before)) :
    physicalRosterH result.2 = physicalRosterH before :=
  keeps_bind _ _ (keeps_simulate _ (build_seal_handler_physical_roster setup codec view failure allocation) _)
    (fun _ => keeps_bind _ _ (keeps_record_kind _ _) (fun _ => keeps_pure _)) before result supported
end Seal

/-- The real commitment-hash callback retains its actual digest/erased transcript and full physical roster. -/
theorem build_record_hash_physical_roster (erased transcript : commitment.CommitmentTranscript)
    (before : StateH n source P KemSK) (result : RegistrationNativePlatformCommitment.HashReply × StateH n source P KemSK)
    (supported : result ∈ support ((recordHashH setup codec erased transcript).run before)) :
    physicalRosterH result.2 = physicalRosterH before :=
  keeps_bind _ _ (build_record_physical_roster setup codec _) (fun _ => keeps_pure _) before result supported

attribute [local irreducible] AdapterRecordHelperRouting.route AdapterRegistrationWriterRequestExtraction.encodeResponse

/-- Every original record writer path and its post-reply marker preserve the whole physical roster and actual reached platform state. -/
theorem build_writer_physical_roster (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : StateH n source P KemSK)
    (result : RustM (core.option.Option (Slice U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((writeRecordH helper request).run before)) :
    physicalRosterH result.2 = physicalRosterH before :=
  keeps_bind _ _ (keeps_map _ _ (keeps_simulate _ (fun query => keeps_platform (helper query)) _))
    (fun _ => keeps_bind _ _ (keeps_record_kind _ _) (fun _ => keeps_pure _)) before result supported

/-- Actual signing retains all source sampling and chronological signing-history effects while keeping the physical roster. -/
theorem build_signing_physical_roster (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationSigningShared.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((signingH credential query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  cases query with
  | hash request => exact keeps_hash _ before result supported
  | sign request payload digest =>
    apply keeps_bind _ _ (keeps_sampled _) _ before result supported
    intro reply
    apply keeps_bind _ _ _ (fun _ => keeps_pure _)
    intro current actual member
    simp only [nativeWorkH, StateT.run, map_pure] at member
    exact (congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ member)).trans rfl

/-- The original response encoder retains every writer branch and reached platform state while preserving the physical roster. -/
theorem build_encoder_physical_roster (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : StateH n source P KemSK)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((encodeResponseH writer view).run before)) :
    physicalRosterH result.2 = physicalRosterH before :=
  keeps_simulate _ (fun query => keeps_platform (writer query)) _ before result supported

/-- Typed Server installation keeps every physical owner while performing its actual vacancy test, administrative charge and Server peer update. -/
theorem build_install_physical_roster (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
    (before : StateH n source P KemSK) (result : Bool × StateH n source P KemSK)
    (supported : result ∈ support ((installKernelH key binding kernel).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [installKernelH, worldWorkH, nativeWorkH, StateT.run, map_pure] at supported
  have same := OracleComp.eq_of_mem_support_pure _ supported
  apply (congrArg (fun point => physicalRosterH point.2) same).trans
  change (installServerKernelH key binding kernel before.1.1.server.world.world).2.owners = before.1.1.server.world.world.owners
  unfold installServerKernelH
  dsimp only
  split <;> first | rfl | split <;> rfl

/-- Original owned-AD hashing retains the real shared cache and digest conversion while preserving the physical roster. -/
theorem build_ad_hash_physical_roster (request : registration.HashRequest)
    (before : StateH n source P KemSK) (result : RegistrationServerAdHash.DigestReply × StateH n source P KemSK)
    (supported : result ∈ support ((adHashH request).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [adHashH, bind_pure_comp] at supported
  exact keeps_map _ _ (keeps_hash _) before result supported


private inductive BuildSuffixQuery where
  | sealed (request : record_effects.AeadSealRequest)
  | hash (request : commitment.CommitmentTranscript)
  | write (request : record_effects.RecordWriteRequest)
  | signing (request : RegistrationSigningShared.Spec.Domain)
  | encode (request : registration.SignedResponseView)
  | install (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
private abbrev BuildSuffixSpec : OracleSpec BuildSuffixQuery
  | .sealed _ => RustM AdapterSealNative.Output
  | .hash _ => RegistrationNativePlatformCommitment.HashReply
  | .write _ => RustM (core.option.Option (Slice U8))
  | .signing request => RegistrationSigningShared.Spec.Range request
  | .encode _ => RustM (core.option.Option (alloc.vec.Vec U8))
  | .install _ _ _ => Bool

private def buildSuffixFree (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    OracleComp BuildSuffixSpec (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
    (fun request => BuildSuffixSpec.query (.sealed request))
    (fun request => BuildSuffixSpec.query (.hash request))
    (fun request => BuildSuffixSpec.query (.write request))
    (fun request => BuildSuffixSpec.query (.signing request))
    (fun request => BuildSuffixSpec.query (.encode request))
    (fun key binding kernel => BuildSuffixSpec.query (.install key binding kernel)) control pending

set_option backward.isDefEq.respectTransparency false in
private theorem buildSuffix_interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl BuildSuffixSpec m) (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    simulateQ impl (buildSuffixFree control pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (fun request => impl (.sealed request)) (fun request => impl (.hash request))
        (fun request => impl (.write request)) (fun request => impl (.signing request))
        (fun request => impl (.encode request))
        (fun key binding kernel => impl (.install key binding kernel)) control pending := by
  simpa only [buildSuffixFree, simulateQ_spec_query] using
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.suffix_map (simulateQ_isMonadHom impl)
      (fun request => BuildSuffixSpec.query (.sealed request))
      (fun request => BuildSuffixSpec.query (.hash request))
      (fun request => BuildSuffixSpec.query (.write request))
      (fun request => BuildSuffixSpec.query (.signing request))
      (fun request => BuildSuffixSpec.query (.encode request))
      (fun key binding kernel => BuildSuffixSpec.query (.install key binding kernel)) control pending)

section Completion
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private noncomputable def rosterSuffix : QueryImpl BuildSuffixSpec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .sealed request => sealingH setup codec view failure allocation request
  | .hash request => recordHashH setup codec erased request
  | .write request => writeRecordH helper request
  | .signing request => signingH credential request
  | .encode request => encodeResponseH writer request
  | .install key binding kernel => installKernelH key binding kernel

private theorem rosterSuffix_keeps (query : BuildSuffixSpec.Domain) :
    RosterKeeps (rosterSuffix (n := n) setup codec credential view failure allocation erased helper writer query) :=
  match query with
  | .sealed request => build_sealing_physical_roster setup codec view failure allocation request
  | .hash request => build_record_hash_physical_roster setup codec erased request
  | .write request => build_writer_physical_roster helper request
  | .signing request => build_signing_physical_roster credential request
  | .encode request => build_encoder_physical_roster writer request
  | .install key binding kernel => build_install_physical_roster key binding kernel

/-- The complete unchanged dynamic Build suffix preserves every physical owner on all outcomes under any same cell interpreter. Every original stateful leaf frame is discharged internally. -/
theorem build_completion_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp) (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  have member := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  have interpreted := buildSuffix_interpreted
    (rosterSuffix (n := n) setup codec credential view failure allocation erased helper writer) control pending
  simp only [rosterSuffix] at interpreted
  rw [← interpreted] at member
  exact keeps_simulate _ (rosterSuffix_keeps setup codec credential view failure allocation erased helper writer)
    (buildSuffixFree control pending) before result member
end Completion

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_primitive_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_primitive_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_shared_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_shared_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_seal_handler_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_seal_handler_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_sealing_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_sealing_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_hash_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_hash_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_writer_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_writer_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_signing_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_signing_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_encoder_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_encoder_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_install_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_install_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_ad_hash_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_ad_hash_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_completion_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_completion_physical_roster
