-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSelectedDriver
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceServerProgress
/-! The first genuine admitted atom receipt has private fresh ordinal zero. The classification follows from the actual chronological cache and reply coherence, retaining the exact source coordinate and full reached handle state rather than comparing interpreted bytes. Original replay-aware retention keeps this same root in the actual reached root map and capability roster. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Exact coherence and chronology classify the sole admitted atom receipt as the selected private root at index zero. -/
theorem first_atom_receipt_root (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (empty : before.2.1.2.2 = []) (valid : InvW hmac after.2)
    (chronology : CacheChronology 0 after.2)
    (receipt : ServerReceipt before after RegistrationNativeSecretWord.Word.atom ready) :
    after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] := by
  rcases receipt with ⟨entry, handle, reads, observed, atom, reply, admitted, reference, rooted⟩
  have singleton : after.2.1.2.2 = [entry] := by simpa only [empty, List.nil_append] using reads
  have recorded : entry ∈ after.2.1.2.2 := by rw [singleton]; exact List.mem_singleton_self _
  have origin := receipt_origin hmac 0 after.2 valid chronology entry recorded handle reply
  have coordinate : coordinateH entry = some
      (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.original) := by
    simp only [coordinateH, atom, admitted, ite_true]
  have labels : labelsH after.2.1.2.2 =
      [RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.original] := by
    simp only [singleton, labelsH, List.filterMap_cons, coordinate, List.filterMap_nil]
  rcases origin with ⟨_kind, classified⟩
  rw [coordinate, labels] at classified
  dsimp only at classified
  have first := RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_new
    (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.original) [] (by simp)
  have root : handle = .root := classified.2.mpr (by
    simpa only [List.nil_append, List.toFinset_nil, Finset.card_empty] using first)
  exact ⟨rooted.trans root, by simpa only [root] using observed⟩

/-- Actual entry internally propagates coherence and chronology from its incoming empty private cache to its sole atom receipt. -/
theorem entry_first_root {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (cells : QueryImpl CellSpec ProbComp)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (prior : InvW cfg.setup.hmac before.2)
    (emptyCache : before.2.2 = (∅, 0)) (emptyReads : before.2.1.2.2 = [])
    (supported : (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), after) ∈ support
      (simulateQ cells ((simulateQ
        (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed 0)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server status authenticated)).run before))) :
    after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] := by
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  have valid := server_program_inv cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed 0 _ before _ prior original
  have initialChronology : CacheChronology 0 before.2 := by
    change CacheLog 0 (labelsH before.2.1.2.2) before.2.2
    rw [emptyCache, emptyReads]
    exact cacheLog_empty 0
  have progress := server_program_progress cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge exposed 0 _ before _ original
  have receipt := server_admission_receipt cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge exposed 0 9
    (agreement.begin_server_agreement server status authenticated)
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial RegistrationNativeSecretWord.Word.atom
    before _ ready original rfl
  exact first_atom_receipt_root cfg.setup.hmac before after ready emptyReads valid
    (progress.chronology initialChronology) receipt

section RawFrame
variable {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual raw Create result retains the original reference frame through its reply-only public map. -/
theorem raw_create_reference_frame (cfg : Runtime n source P KemSK E base) (index parsed : Nat)
    (cells : QueryImpl CellSpec ProbComp) (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before))) :
    ReferenceFrame before result.2 := by
  rw [raw_create_run cfg index parsed edPin mlPin keyId before, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_trusted_frame cfg
    (RegistrationNativeBeaconFrontend.create cfg.setup source edPin mlPin keyId) before actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ member)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual raw Bundle result retains the original reference frame through its exact original byte conversion. -/
theorem raw_bundle_reference_frame (cfg : Runtime n source P KemSK E base) (index parsed : Nat)
    (cells : QueryImpl CellSpec ProbComp) (owner : Nat) (before : StateH n source P KemSK)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before))) :
    ReferenceFrame before result.2 := by
  rw [raw_bundle_run cfg index parsed owner before, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_frame cfg owner before actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ member)

end RawFrame

/-- Actual retention preserves its reached root map, cache and permanent receipt trace on every original Rust outcome. -/
theorem retain_root_fields (cells : QueryImpl CellSpec ProbComp)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((retainReferenceH ready).run before))) :
    result.2.1.1.roots = before.1.1.roots ∧ result.2.2 = before.2 ∧ result.2.1.2.2 = before.1.2.2 := by
  rw [retain_reference_run, simulateQ_pure, mem_support_pure_iff] at supported
  subst result
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready
      (frontendPartH before.1.1.server) <;>
    simp only [retainedResult, actual] <;> trivial

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Same-cold raw Create and Bundle supports derive the empty private root cache, empty permanent trace and coherence internally. -/
theorem cold_raw_publication_roots
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (cells : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (owner : Nat)
    (createdReply : Option Nat × List (Option Handle)) (createdAfter : StateH n control Unit Unit)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    (createdReply, createdAfter) ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) →
    result ∈ support (simulateQ cells ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run createdAfter)) →
    result.2.2 = (∅, 0) ∧ result.2.1.2.2 = [] ∧ InvW cfg.setup.hmac result.2 := by
  dsimp only
  intro created published
  let cfg := controlRuntime initial prepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  have first := raw_create_reference_frame cfg index parsed cells edPin mlPin keyId before
    (createdReply, createdAfter) created
  have second := raw_bundle_reference_frame cfg index parsed cells owner createdAfter result published
  have combined := referenceFrame_trans before createdAfter result.2 first second
  exact ⟨combined.cache, combined.reads,
    referenceFrame_inv cfg.setup.hmac before result.2
      (cold_inv cfg.setup.hmac (RegistrationNativeKemServerState.project initial.state, ())) combined⟩

/-- The actual matching entry completes with the first selected root handle, deriving its receipt and chronology from the same supported run. -/
theorem control_matching_entry_root
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key =
      (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none)
    (prior : InvW (controlRuntime initial prepared).setup.hmac before.2)
    (emptyCache : before.2.2 = (∅, 0)) (emptyReads : before.2.1.2.2 = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), after) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge true 0)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated)).run before)) ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, bound⟩ := control_matching_entry_supported initial prepared 0 world stop
    server authenticated before matching fresh
  exact ⟨ready, after, member, bound,
    entry_first_root cfg true _ server .Fresh authenticated before after ready prior emptyCache emptyReads member⟩

/-- Actual replay-aware reference retention keeps the same selected root, capability and current roster without replacing any reached state. -/
theorem control_reference_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (reserve : StateT Unit ProbComp Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = [])
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key =
      (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none)
    (prior : InvW (controlRuntime initial prepared).setup.hmac before.2)
    (emptyCache : before.2.2 = (∅, 0)) (emptyReads : before.2.1.2.2 = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (referenceClientRun cfg reserve true 0 world stop server authenticated before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  obtain ⟨ready, middle, member, bound, rooted, observed⟩ := control_matching_entry_root initial prepared world stop
    server authenticated before matching fresh prior emptyCache emptyReads
  have frame := server_driver_interpreted_image cfg true 0 cells
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated) before
    (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), middle) member
  have consumed := congrArg (fun image => image.consumed) frame
  have roster := congrArg (fun image => image.sessions) frame
  have pin := congrArg (fun image => image.pin) frame
  have current := congrArg (fun image => image.control) frame
  obtain ⟨after, retained, sessions, retainedPin, retainedControl⟩ := retain_empty_supported ready middle.2
    (consumed.trans empty) world stop cfg.setup.source
  have roots := retain_root_fields cells ready middle.2
    (.ok (some middle.2.1.1.server.sessions.length), after) retained
  refine ⟨ready, (middle.1, after), ?_, sessions.trans (congrArg (fun xs => xs ++ [some ready]) roster),
    bound, (congrArg (fun values => values ready.reference) roots.1).trans rooted, observed,
    retainedPin.trans pin, retainedControl.trans current⟩
  rw [reference_client_run, mem_support_bind_iff]
  refine ⟨(.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), middle), member, ?_⟩
  rw [reference_finish_run, support_map]
  refine ⟨(.ok (some middle.2.1.1.server.sessions.length), after), retained, ?_⟩
  exact Prod.ext (congrArg (fun length => RustM.ok (some length)) (congrArg List.length roster)) rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_atom_receipt_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_atom_receipt_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.entry_first_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.entry_first_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_reference_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_reference_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_reference_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_reference_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_root_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_root_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_raw_publication_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_raw_publication_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_entry_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_entry_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_reference_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_reference_root_supported
