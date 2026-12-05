-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight
/-! Actual completion stages run over a one-use frontend and the complete reached H state. Exact nested-state lifting retains both returned states through occupancy, AD hashing, reservation and service publication; concrete token and constructor fields must be discharged by the same initialized prefix. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual frontend lift retains its local frontend and the complete base poststate under any cell interpretation. -/
theorem frontend_lift_run {Value : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    simulateQ cells (((StateT.lift work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Value).run front).run before) =
      (fun actual => ((actual.1, front), actual.2)) <$> simulateQ cells (work.run before) := by
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map]

private theorem frontend_map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S A B : Type}
    (observe : A → B) (work : StateT S m A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Lifting the actual AD hash through the frontend leaves the unchanged original derive computation and every base poststate intact. -/
theorem derive_frontend_lift (pending : RegistrationBoundKeySchedule.PublicAd) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
      (fun request => StateT.lift (adHashH request)) pending :
        StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
          (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
          (RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState))) =
      StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH pending) := by
  funext front
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive,
    requested, frontend_map_apply, StateT.lift, bind_pure_comp, Functor.map_map, map_pure, Prod.map_def, id_eq]
  all_goals rfl

private theorem frontend_bind_apply {m : Type → Type} [Monad m] {S A B : Type}
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem frontend_pure_apply {m : Type → Type} [Monad m] {S A : Type}
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The original frontend commit uses the actual service reply and reached H state on every Rust outcome. -/
theorem frontend_finished_run {Encoded : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Encoded)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    simulateQ cells
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service current reference initial).run front).run before) =
      (fun actual => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit actual.1 front, actual.2)) <$>
        simulateQ cells ((service current reference initial).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished,
    StateT.run, StateT.lift, frontend_bind_apply, frontend_pure_apply,
    bind_pure_comp, frontend_map_apply, simulateQ_map, Functor.map_map]
  rfl

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual vacant completion has one coherent supported AD/service/commit path from its local original admission fields. -/
theorem control_after_occupancy_supported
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
  obtain ⟨ad, resumed, candidate, binding, applicationEq⟩ :=
    lookup_resume_admitted current next pin ready application one samePin sameBinding allocated
  obtain ⟨derived, derivedSupport⟩ := OracleComp.support_nonempty
    (simulateQ cells ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH ad).run before))
  obtain ⟨descriptor, returned, descriptorCandidate, descriptorApp, descriptorPin, frame, store, _image⟩ :=
    ad_derive_supported cells ad before derived derivedSupport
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
  refine ⟨ad, descriptor, derived.2, published, serviced.2, candidate, binding, applicationEq,
    descriptorCandidate, descriptorApp.trans applicationEq,
    (by simpa only [binding, samePin] using descriptorPin),
    (by simpa only [← returned] using derivedSupport),
    (by simpa only [← servicedReply] using servicedSupport),
    (by simpa only [descriptorCandidate, candidate, completionCandidate] using publishedControl),
    (by simpa only [descriptorCandidate, candidate, completionCandidate] using publishedId), ?_⟩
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

/-- Actual pin, size and vacancy gates compose the same reached occupancy charge with the original successful completion path. -/
theorem control_frontend_complete_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential) (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (next : U64) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (one : application.val.length = 1)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (samePin : ready.agreement.binding.server_pin = front.pin)
    (sameBinding : ready.agreement.pending.server_binding = front.pin.binding)
    (pinKey : front.pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id front.control = .ok (.Ok next))
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    let service := buildServiceH (n := n) cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ∃ (published : peer.PublishedPeer (alloc.vec.Vec U8)) (after : StateH n control Unit Unit),
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      ((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩ }), after) ∈ support (simulateQ cells
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
          (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
          service ready application).run front).run before)) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  let service := buildServiceH (n := n) cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
  obtain ⟨ad, descriptor, hashAfter, published, after, _candidate, _binding, _application,
      _descriptorCandidate, _descriptorApp, _descriptorPin, _derived, _serviced, publishedControl, publishedId, completed⟩ :=
    control_after_occupancy_supported initial prepared owned root direction stop front.control next front.pin ready application
      one samePin sameBinding pinKey allocated front (buildPresenceAfter before) selected
      ((server_store_render cfg.setup.source root before (buildPresenceAfter before)
        (presence_after_fields before).2.1).trans found) vacant
      (by rw [(presence_after_fields before).1.roots, rooted])
  refine ⟨published, after, publishedControl, publishedId, ?_⟩
  rw [frontend_pin_run]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin,
    lookup_begin_at front.control next front.pin ready application allocated,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight.one application one next,
    ↓reduceIte, StateT.run_bind, simulateQ_bind, frontend_lift_run]
  rw [peer_present_run, source_peer_absent cfg.setup.source root before next selected found vacant]
  simpa only [map_pure, pure_bind] using completed

/-- Actual token zero is consumed once before the same pin, vacancy, AD and service path; all reached H effects and other frontend fields are retained. -/
theorem control_frontend_build_zero_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential) (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (next : U64) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (one : application.val.length = 1)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (roster : front.sessions = [some ready])
    (samePin : ready.agreement.binding.server_pin = front.pin)
    (sameBinding : ready.agreement.pending.server_binding = front.pin.binding)
    (pinKey : front.pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id front.control = .ok (.Ok next))
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    let service := buildServiceH (n := n) cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ∃ (published : peer.PublishedPeer (alloc.vec.Vec U8)) (after : StateH n control Unit Unit),
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      ((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩, sessions := [none] }), after) ∈ support
        (simulateQ cells (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
          adHashH pinSelectionH (platformWorkH cfg.reservePeer)
          (fun key => worldWorkH (effectsH (.inr (.peerPresent key)))) service 0 (some application)).run front).run before)) := by
  dsimp only
  rw [frontend_take_zero_run (controlRuntime initial prepared) ready application front roster before]
  exact control_frontend_complete_supported initial prepared owned root direction stop next ready application one
    { front with sessions := [none] } samePin sameBinding pinKey allocated before selected found vacant rooted

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_lift_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_lift_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.derive_frontend_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.derive_frontend_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_finished_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_finished_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_occupancy_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_occupancy_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_complete_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_complete_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_build_zero_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_build_zero_supported
