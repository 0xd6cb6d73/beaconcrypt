-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSuffixSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion
/-! Exact actual suffix transport combines its internally derived coin-only execution with the frozen complete source projection. The supplied pending material, context and opaque kernel stay fixed, and all source and platform effects remain at their reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
section General
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
private theorem source_pure_keeps {A : Type} (value : A) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps
      (pure value : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) A) :=
  fun before previous _result _next supported =>
    congrArg (fun actual => RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.fields actual.1.2)
      (OracleComp.eq_of_mem_support_pure ((value, before), previous) supported)

private theorem source_bind_keeps {A B : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) A)
    (next : A → StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) B)
    (first : RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps work)
    (rest : ∀ value, RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps (next value)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps (work >>= next) :=
  fun before previous result platform supported =>
    let ⟨actual, called, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
    (rest actual.1.1 actual.1.2 actual.2 result platform continued).trans
      (first before previous actual.1 actual.2 called)

private theorem source_simulate_keeps {J A : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp)))
    (steps : ∀ query, RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps (impl query))
    (work : OracleComp spec A) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps (simulateQ impl work) :=
  OracleComp.inductionOn
    (fun value => source_pure_keeps value)
    (fun query next ih => by
      simpa only [simulateQ_bind, simulateQ_spec_query] using
        (source_bind_keeps (impl query) (fun value => simulateQ impl (next value)) (steps query) ih)) work

private theorem source_hash_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (erased transcript : commitment.CommitmentTranscript) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps
      (RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := RegistrationServerRoleBackend.State) coins setup codec erased transcript) :=
  source_bind_keeps _ _
    (RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.records coins setup codec _)
    (fun _ => source_pure_keeps _)

private theorem source_write_keeps
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps
      (RegistrationNativePlatformSourceBuild.write (n := n) helper request) :=
  fun before previous result next supported =>
    congrArg (fun world => world.1.server)
      (RegistrationNativePlatformSourceBuild.write_native helper request before previous (result, next) supported).1

private inductive SourceAeadQuery where
  | sealed (request : record_effects.AeadSealRequest)
  | hash (request : commitment.CommitmentTranscript)
  | write (request : record_effects.RecordWriteRequest)
private abbrev SourceAeadSpec : OracleSpec SourceAeadQuery
  | .sealed _ => RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))
  | .hash _ => RegistrationNativePlatformCommitment.HashReply
  | .write _ => RustM (core.option.Option (Slice U8))
private def sourceAeadFree (pending : registration.ServerRecordAead) :
    OracleComp SourceAeadSpec (RustM RegistrationServerRecordExecutor.Result) :=
  RegistrationNativePlatformSourceRecord.fromAeadWithHash
    (fun request => SourceAeadSpec.query (.sealed request))
    (fun request => SourceAeadSpec.query (.hash request))
    (fun request => SourceAeadSpec.query (.write request)) pending

set_option backward.isDefEq.respectTransparency false in
private theorem sourceAead_interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl SourceAeadSpec m) (pending : registration.ServerRecordAead) :
    simulateQ impl (sourceAeadFree pending) =
      RegistrationNativePlatformSourceRecord.fromAeadWithHash
        (fun request => impl (.sealed request)) (fun request => impl (.hash request))
        (fun request => impl (.write request)) pending := by
  simpa only [sourceAeadFree, simulateQ_spec_query] using
    (RegistrationNativePlatformSourceRecord.fromAeadWithHash_map (simulateQ_isMonadHom impl)
      (fun request => SourceAeadSpec.query (.sealed request))
      (fun request => SourceAeadSpec.query (.hash request))
      (fun request => SourceAeadSpec.query (.write request)) pending)

variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private noncomputable def sourceAeadImpl (coins : QueryImpl unifSpec (StateT P ProbComp)) :
    QueryImpl SourceAeadSpec (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
  | .sealed request => RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation request
  | .hash request => RegistrationNativePlatformSourceSeal.hash coins setup codec erased request
  | .write request => RegistrationNativePlatformSourceBuild.write helper request

private theorem sourceAeadImpl_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) (query : SourceAeadSpec.Domain) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps
      (sourceAeadImpl (n := n) setup codec view failure allocation erased helper coins query) :=
  match query with
  | .sealed request => RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.sealing
      coins setup codec view failure allocation request
  | .hash request => source_hash_keeps setup codec coins erased request
  | .write request => source_write_keeps helper request

set_option backward.isDefEq.respectTransparency false in
/-- Every supported actual source AEAD/hash/write result preserves the complete optional Server store while retaining all other reached Local and platform effects. -/
theorem source_aead_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) (pending : registration.ServerRecordAead) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps (n := n)
      (RegistrationNativePlatformSourceRecord.fromAeadWithHash
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased)
        (RegistrationNativePlatformSourceBuild.write helper) pending) :=
  (congrArg (fun work => RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.Keeps work)
    (sourceAead_interpreted (sourceAeadImpl (n := n) setup codec view failure allocation erased helper coins) pending)).mp
    (source_simulate_keeps (sourceAeadImpl setup codec view failure allocation erased helper coins)
      (sourceAeadImpl_keeps setup codec view failure allocation erased helper coins) (sourceAeadFree pending))

/-- The same actual dynamic suffix under any fixed World and stop has the original complete source projection, with its input material and kernel unchanged. -/
theorem completion_any_world_source (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteLocalWork
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
          (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
          (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
          (RegistrationNativePlatformSourceBuild.write helper)
          (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential))
          (RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins)
          (RegistrationNativePlatformSourceBuild.encode writer) control
          (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root) pending))).run
            (projW setup.source root before) :=
  (congrArg (fun work => Prod.map id (projW setup.source root) <$> work)
    (build_completion_interpret setup codec credential view failure allocation erased helper writer control pending before
      (CellService.impl setup.source world stop) (CellService.impl setup.source (CellService.ofRoot setup.source root) (fun _ => 0))
      CellService.coins)).trans
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.completion_suffix_source setup codec credential
      view failure allocation erased helper writer root control pending before)

end General

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat} {Reader Response : Type}
local notation "sourceCoins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "controlSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac
local notation "keyView" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView
local notation "sourceAllocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "sourceErased" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased
local notation "sourceHelper" => RegistrationNativePlatformConcreteSource.helper
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
local notation "sourceWriter" => RegistrationNativePlatformConcreteSource.writer
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets

/-- The configured actual from-AEAD source completion derives record, publication and installation success from its local concrete admission fields. -/
theorem control_source_complete_aead (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (control : pqxdh.ServerState) (pending : registration.ServerRecordAead) (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.seal.context.plaintext = pending.state.application)
    (prefixed : pending.pending.seal.context.prefix = .Some header)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (matching : pending.state.binding.server_pin.public_key = credential.publicKey)
    (allocated : pqxdh.server_next_key_id control = .ok (.Ok pending.state.candidate.key_id))
    (nextId : pending.state.candidate.next_state.last_key_id = pending.state.candidate.key_id)
    (before : RegistrationServerRootCompiler.Local n) (selected : PqxdhRecordLiftWorld.Server)
    (found : before.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.state.candidate.key_id = none) (previous : Unit)
    (result : (RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8)) × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
      (RegistrationNativePlatformSourceSeal.sealing sourceCoins controlSetup codec keyView () sourceAllocation)
      (RegistrationNativePlatformSourceSeal.hash sourceCoins controlSetup codec sourceErased)
      (RegistrationNativePlatformSourceBuild.write sourceHelper)
      (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
      (RegistrationNativePlatformServerCompletion.capability sourceCoins)
      (RegistrationNativePlatformSourceBuild.encode sourceWriter) control pending).run before).run previous)) :
    ∃ published, result.1.1 = .ok (.Ok published) ∧ published.control = pending.state.candidate.next_state ∧
      published.key_id = pending.state.candidate.key_id ∧ ∃ current peer,
        result.1.2.world.1.server = some current ∧ current.records.server.peers published.key_id = some peer := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨record, called, continued⟩ := supported
  obtain ⟨completed, returned, candidate, binding, _recordKernel, length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead.from_aead controlHmac codec pending header
      one context prefixed raw before previous record called
  have recordFrame : record.1.2.world.1.server = before.world.1.server :=
    source_aead_keeps controlSetup codec keyView () sourceAllocation sourceErased sourceHelper sourceCoins pending
      before previous record.1 record.2 called
  simp only [returned, RegistrationNativePlatformServerCompletion.continueResult,
    StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨publication, publishedSupport, installedSupport⟩ := continued
  obtain ⟨published, publishedReply, _kernel, _control⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.program completed
      ((congrArg (fun value => value.server_pin.public_key) binding).trans matching) (by omega)
      record.1.2 record.2 publication publishedSupport
  have publicationFrame : publication.1.2.world.1.server = record.1.2.world.1.server :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication sourceCoins
      (RegistrationNativeMldsa.owned source credential) sourceWriter completed
      record.1.2 record.2 publication.1 publication.2 publishedSupport
  have packedSupport : (.ok (.Ok published), (publication.1.2, publication.2)) ∈ support
      ((RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerPublication.program
        (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
        (RegistrationNativePlatformSourceBuild.encode sourceWriter) completed)).run (record.1.2, record.2)) := by
    simpa only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map] using
      (show (.ok (.Ok published), (publication.1.2, publication.2)) ∈
          (fun actual => (actual.1.1, (actual.1.2, actual.2))) '' support
            (((RegistrationNativePlatformServerPublication.program
              (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
              (RegistrationNativePlatformSourceBuild.encode sourceWriter) completed).run record.1.2).run record.2) from
        ⟨publication, publishedSupport, congrArg (fun value => (value, (publication.1.2, publication.2))) publishedReply⟩)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack] at packedSupport
  obtain ⟨_keptKernel, fullBinding, fullControl⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains
      (fun query => RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential) query))
      (fun view => RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformSourceBuild.encode sourceWriter view))
      completed published (record.1.2, record.2) (publication.1.2, publication.2) packedSupport
  have actualId : published.binding.assigned_key_id = pending.state.candidate.key_id := by
    simp only [fullBinding, RegistrationPublication.completedBinding, candidate]
  obtain ⟨after, inserted, _owners, _seeds, _used, current, currentFound, peer⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert.insert control published
      (by simpa only [fullControl, candidate, nextId] using allocated) publication.1.2 selected
      (publicationFrame.trans (recordFrame.trans found)) (by simpa only [actualId] using vacant)
  simp only [publishedReply, inserted, StateT.run_pure, mem_support_pure_iff] at installedSupport
  exact ⟨⟨published.control, published.binding.assigned_key_id, published.encoded⟩,
    congrArg (fun value => value.1.1) installedSupport,
    fullControl.trans (congrArg pqxdh.ServerRegistrationCandidate.next_state candidate), actualId,
    current, _, (congrArg (fun value => value.1.2.world.1.server) installedSupport).trans currentFound, peer⟩

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_aead_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.source_aead_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_any_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_any_world_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_complete_aead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_complete_aead
