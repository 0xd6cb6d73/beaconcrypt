-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCompletionCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAdHashReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildContext
/-! The actual original AD derive, selected-root service and frontend commit retain one joint hash receipt at the same reached state. Exact pending-binding provenance and hash preimage are recorded explicitly rather than inferred from completed public fields. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

section General
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- The configured dynamic completion uses its unchanged actual from-AEAD callbacks and keeps the same entry shared cache under any fixed World and stop. -/
theorem completion_work_shared_cache
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) (current : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((completionWorkH cfg current pending).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 :=
  completion_h_entry_shared_cache cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    root world stop current pending before result supported

/-- The actual selected-root service preserves the original AD entry receipt through its charged schedule and unchanged completion, with all reached effects retained. -/
theorem control_service_shared_cache
    (root : PqxdhSecretInputKdf.RootOutput) (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (rooted : before.1.1.roots reference = .root)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
      ((buildServiceH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference descriptor).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 := by
  obtain ⟨pending, run, _fields⟩ := build_service_control_context_run cfg direction stop current reference descriptor before rooted
  rw [run] at supported
  exact completion_work_shared_cache cfg root (controlWorld direction) stop current pending (buildScheduleAfter before) result supported

end General

/-- A response-bearing Build retains the exact original Server AD pending binding/preimage, actual resume and descriptor in the reached shared cache. -/
def BuildAdReceipt (binding : session.RegistrationBinding) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (after : StateH n source P KemSK) : Prop :=
  ∃ (ad : RegistrationBoundKeySchedule.PublicAd) (digest : CtxRomAuth.CtxDigest)
    (initial : registration.ServerInitialKdf),
    ad.binding = binding ∧ ad.candidate = descriptor.candidate ∧
    PqxdhRefinement.absBytes ad.input = RegistrationAd.preimage ad.binding (RegistrationAd.serverView ad.candidate) ∧
    (RegistrationBoundKeySchedule.restoreAd ad RegistrationBoundKeySchedule.zero).resume
      (.Some (RegistrationAuthenticationShared.digestArray digest)) = .ok (.Ok initial) ∧
    RegistrationBoundKeySchedule.publicInitial initial = descriptor ∧
    sharedCacheH after ((), PqxdhRefinement.absBytes ad.input) = some digest

/-- Cache extension carries the same original Server AD witness through later reached effects without changing its pending binding, descriptor or digest. -/
theorem build_ad_receipt_cache (binding : session.RegistrationBinding) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (before after : StateH n source P KemSK) (cache : sharedCacheH before ≤ sharedCacheH after)
    (receipt : BuildAdReceipt binding descriptor before) : BuildAdReceipt binding descriptor after := by
  obtain ⟨ad, digest, initial, sameBinding, candidate, input, resumed, projected, cached⟩ := receipt
  exact ⟨ad, digest, initial, sameBinding, candidate, input, resumed, projected, cache cached⟩

/-- The actual vacant lookup derives successful public AD admission with its exact allocated candidate and unchanged binding/application. -/
theorem lookup_resume_admitted_preimage (current : pqxdh.ServerState) (next : U64)
    (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (one : application.val.length = 1)
    (samePin : ready.agreement.binding.server_pin = pin)
    (sameBinding : ready.agreement.pending.server_binding = pin.binding)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok next)) :
    ∃ pending : RegistrationBoundKeySchedule.PublicAd,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume
        ⟨current, pin, ready, application, next⟩ false = .ok (.Ok pending) ∧
      pending.candidate = completionCandidate current next ready.agreement.pending pin.binding ∧
      pending.binding = ready.agreement.binding ∧ pending.application = application ∧
      PqxdhRefinement.absBytes pending.input = RegistrationAd.preimage pending.binding (RegistrationAd.serverView pending.candidate) := by
  have nonempty : core.slice.Slice.is_empty application = .ok false := by
    simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
      Slice.len, one]
    rfl
  have owner : ready.agreement.binding.matches_server pin = .ok true := by
    rw [SessionBinding.matches_server_refines]
    simp only [samePin, SessionBinding.sameServerPin, and_self, decide_true]
  obtain ⟨pending, returned, candidate, binding, _root, applicationEq, input⟩ :=
    RegistrationAd.server_preparation_selects_exact_ad current pin .Available
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) application
      (completionCandidate current next ready.agreement.pending pin.binding) nonempty owner
      (prepare_candidate_at current next ready.agreement.pending pin.binding sameBinding allocated)
  refine ⟨RegistrationBoundKeySchedule.publicAd pending, ?_, candidate, binding, applicationEq,
    (by simpa only [RegistrationBoundKeySchedule.publicAd, candidate, binding] using input)⟩
  change (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
    registration.begin_server_completion current pin .Available
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) application) = _
  rw [returned]
  rfl

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual vacant completion has one coherent supported AD/service/commit path from its local original admission fields. -/
theorem control_after_occupancy_ad_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential) (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (next : U64) (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (one : application.val.length = 1)
    (samePin : ready.agreement.binding.server_pin = pin)
    (sameBinding : ready.agreement.pending.server_binding = pin.binding)
    (pinKey : pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok next))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    let service := buildServiceH (n := n) cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ∃ (ad : RegistrationBoundKeySchedule.PublicAd) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
      (hashAfter : StateH n control Unit Unit) (published : peer.PublishedPeer (alloc.vec.Vec U8))
      (after : StateH n control Unit Unit),
      ad.candidate = completionCandidate current next ready.agreement.pending pin.binding ∧
      ad.binding = ready.agreement.binding ∧ ad.application = application ∧
      descriptor.candidate = ad.candidate ∧ descriptor.application = application ∧ descriptor.binding.server_pin = pin ∧
      (.ok (.Ok descriptor), hashAfter) ∈ support (simulateQ cells
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH ad).run before)) ∧
      (.ok (.Ok published), after) ∈ support (simulateQ cells ((service current ready.reference descriptor).run hashAfter)) ∧
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      BuildAdReceipt ready.agreement.binding descriptor after ∧
      ((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩ }), after) ∈ support (simulateQ cells
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
          (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
          current ⟨current, pin, ready, application, next⟩ false).run front).run before)) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  let service := buildServiceH (n := n) cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
  obtain ⟨ad, resumed, candidate, binding, applicationEq, input⟩ :=
    lookup_resume_admitted_preimage current next pin ready application one samePin sameBinding allocated
  obtain ⟨derived, derivedSupport⟩ := OracleComp.support_nonempty
    (simulateQ cells ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH ad).run before))
  obtain ⟨descriptor, returned, descriptorCandidate, descriptorApp, descriptorPin, frame, store, _image⟩ :=
    ad_derive_supported cells ad before derived derivedSupport
  have actualDerived : (.ok (.Ok descriptor), derived.2) ∈ support
      (simulateQ cells ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH ad).run before)) := by
    simpa only [← returned] using derivedSupport
  obtain ⟨digest, nativeInitial, resumedNative, publicEq, _extension, cached⟩ :=
    derive_ad_shared_receipt cfg.setup.source root (controlWorld direction) stop ad before derived.2 descriptor actualDerived
  obtain ⟨serviced, servicedSupport⟩ := OracleComp.support_nonempty
    (simulateQ cells ((service current ready.reference descriptor).run derived.2))
  obtain ⟨published, servicedReply, publishedControl, publishedId⟩ :=
    control_build_service_success initial prepared owned root direction stop current ready.reference descriptor
      (by simpa only [descriptorApp, applicationEq] using one)
      (by simpa only [descriptorPin, binding, samePin] using pinKey)
      (by simpa only [descriptorCandidate, candidate, completionCandidate] using allocated)
      (by simp only [descriptorCandidate, candidate, completionCandidate])
      derived.2 selected ((server_store_render cfg.setup.source root before derived.2 store).trans found)
      (by simpa only [descriptorCandidate, candidate, completionCandidate] using vacant)
      (by rw [frame.roots, rooted]) serviced servicedSupport
  have cacheStep := control_service_shared_cache cfg root direction stop current ready.reference descriptor derived.2
    (by rw [frame.roots, rooted]) serviced servicedSupport
  have adReceipt : BuildAdReceipt ready.agreement.binding descriptor serviced.2 :=
    ⟨ad, digest, nativeInitial, binding, descriptorCandidate.symm, input, resumedNative, publicEq, cacheStep cached⟩
  refine ⟨ad, descriptor, derived.2, published, serviced.2, candidate, binding, applicationEq,
    descriptorCandidate, descriptorApp.trans applicationEq,
    (by simpa only [binding, samePin] using descriptorPin),
    (by simpa only [← returned] using derivedSupport),
    (by simpa only [← servicedReply] using servicedSupport),
    (by simpa only [descriptorCandidate, candidate, completionCandidate] using publishedControl),
    (by simpa only [descriptorCandidate, candidate, completionCandidate] using publishedId), adReceipt, ?_⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy,
    resumed, derive_frontend_lift, StateT.run_bind, simulateQ_bind]
  rw [frontend_lift_run, mem_support_bind_iff]
  refine ⟨((derived.1, front), derived.2), ?_, ?_⟩
  · rw [support_map]
    exact Set.mem_image_of_mem _ derivedSupport
  · simp only [returned]
    have reserved : simulateQ cells ((platformWorkH cfg.reservePeer).run derived.2) = pure (true, derived.2) :=
      platform_pure_run cells derived.2 true
    simp only [StateT.run_bind, simulateQ_bind, frontend_lift_run]
    rw [reserved]
    simp only [map_pure, pure_bind, ↓reduceIte, frontend_finished_run]
    rw [support_map, Set.mem_image]
    refine ⟨serviced, servicedSupport, ?_⟩
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit, servicedReply,
      publishedControl, publishedId, descriptorCandidate, candidate, completionCandidate]

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_work_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_work_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_service_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_service_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BuildAdReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BuildAdReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_ad_receipt_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_ad_receipt_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lookup_resume_admitted_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lookup_resume_admitted_preimage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_occupancy_ad_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_occupancy_ad_supported
