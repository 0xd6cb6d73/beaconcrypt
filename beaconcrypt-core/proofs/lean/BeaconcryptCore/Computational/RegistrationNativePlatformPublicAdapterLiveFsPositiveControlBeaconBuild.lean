-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconAgreement
/-! Actual Build retains the complete Beacon roster through its original schedule, dynamic suffix and fresh frontend rejoin. The suffix frame uses its exact complete forward source equation only for that unchanged operational field, without inverting kernels or freezing other reached effects. -/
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
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every actual suffix outcome preserves the complete Beacon list through its exact same-result forward projection. -/
theorem completion_beacons (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before))):
    beaconsH result.2 = beaconsH before := by
  have mapped : (result.1, projW setup.source root result.2) ∈ support
      (Prod.map id (projW setup.source root) <$> simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
          (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
          (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before)) := by
    simpa only [support_map] using
      (show (result.1, projW setup.source root result.2) ∈ Prod.map id (projW setup.source root) '' support
        (simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
            (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
            (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before)) from
        ⟨result, supported, rfl⟩)
  rw [completion_any_world_source setup codec credential view failure allocation erased helper writer
    root world stop control pending before] at mapped
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteLocalWork, StateT.run, support_map] at mapped
  obtain ⟨actual, member, same⟩ := mapped
  exact (congrArg (fun value => value.2.1.1.1.beacons) same).symm

end General
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem pure_beacons {A : Type} (value : A) (before : StateH n source P KemSK)
    (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((pure value : HM A).run before)) : beaconsH result.2 = beaconsH before :=
  congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

private theorem lift_beacons {A : Type}
    (work : OracleComp (CellService.Spec + unifSpec) A) (before : StateH n source P KemSK)
    (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((StateT.lift work : HM A).run before)) : beaconsH result.2 = beaconsH before := by
  simp only [StateT.run_lift, bind_pure_comp, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

private theorem record_kind_beacons (kind : RegistrationWorldAgreement.RecordCall) (charged : Bool)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((recordKindH kind charged).run before)) : beaconsH result.2 = beaconsH before := by
  simp only [recordKindH, nativeWorkH, StateT.run, map_pure] at supported
  exact (congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)).trans rfl

/-- All original schedule outcomes preserve the complete Beacon list through both markers and the actual opaque birth. -/
theorem server_schedule_beacons (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK)
    (result : RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)) × StateH n source P KemSK)
    (supported : result ∈ support ((serverScheduleH crypto request).run before)) : beaconsH result.2 = beaconsH before := by
  simp only [serverScheduleH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨first, calledFirst, second, calledSecond, selected, selectedSupport, born, bornSupport, finished⟩ := supported
  have selectedFrame : beaconsH selected.2 = beaconsH second.2 :=
    congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ selectedSupport)
  have bornFrame := lift_beacons _ selected.2 born bornSupport
  have finalFrame : beaconsH result.2 = beaconsH born.2 := by
    cases value : born.1 <;> simp only [value] at finished
    all_goals exact pure_beacons _ born.2 result finished
  exact finalFrame.trans (bornFrame.trans (selectedFrame.trans
    ((record_kind_beacons _ _ first.2 second calledSecond).trans
      (record_kind_beacons _ _ before first calledFirst))))

section Runtime
variable {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Every actual service outcome preserves the complete Beacon list through the same original schedule and reached-state suffix. -/
theorem build_service_beacons (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((buildServiceH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference descriptor).run before))) :
    beaconsH result.2 = beaconsH before := by
  rw [build_service_bind_run] at supported
  obtain ⟨scheduled, called, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  have prior := server_schedule_beacons cfg.setup.source (reference, descriptor) before scheduled
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ called)
  have refused : ∀ value, result ∈ support (pure (value, scheduled.2) : ProbComp _) →
      beaconsH result.2 = beaconsH before := fun value member =>
    (congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure (value, scheduled.2) member)).trans prior
  cases reply : scheduled.1 with
  | fail error =>
    apply refused (.fail error)
    simpa only [reply, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
      StateT.run_pure, simulateQ_pure] using continued
  | div =>
    apply refused .div
    simpa only [reply, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
      StateT.run_pure, simulateQ_pure] using continued
  | ok value => cases value with
    | Err old =>
      apply refused (.ok (.Err old))
      simpa only [reply, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
        StateT.run_pure, simulateQ_pure] using continued
    | Ok pending =>
      exact (completion_beacons cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
        root world stop current pending scheduled.2 result
        (by simpa only [reply, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
          completionWorkH] using continued)).trans prior
end Runtime

private abbrev Front := RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
private abbrev FM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  StateT Front (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A

private def FrontKeeps {A : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : FM n source P KemSK A) : Prop :=
  ∀ front before actual, actual ∈ support (simulateQ cells ((work.run front).run before)) →
    beaconsH actual.2 = beaconsH before

private theorem front_pure_beacons {A : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (value : A) : FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells (pure value) := by
  intro front before actual supported
  simp only [StateT.run_pure, simulateQ_pure] at supported
  exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

private theorem front_bind_beacons {A B : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : FM n source P KemSK A) (next : A → FM n source P KemSK B)
    (first : FrontKeeps cells work) (rest : ∀ value, FrontKeeps cells (next value)) :
    FrontKeeps cells (work >>= next) := by
  intro front before actual supported
  simp only [StateT.run_bind, simulateQ_bind] at supported
  obtain ⟨middle, called, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  exact (rest middle.1.1 middle.1.2 middle.2 actual continued).trans (first front before middle called)

private theorem front_lift_beacons {A : Type} (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (frame : ∀ before actual, actual ∈ support (simulateQ cells (work.run before)) →
      beaconsH actual.2 = beaconsH before) :
    FrontKeeps cells (StateT.lift work) := by
  intro front before actual supported
  rw [frontend_lift_run] at supported
  obtain ⟨result, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => beaconsH point.2) same).trans (frame before result called)

section Frontend
variable {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)
variable (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
local notation "cells" => CellService.impl cfg.setup.source world stop + CellService.coins
local notation "service" => buildServiceH (n := n) cfg.setup
  (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
  cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer

private theorem ad_hash_beacons (request : registration.HashRequest)
    (before : StateH n source P KemSK) (result : RegistrationServerAdHash.DigestReply × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((adHashH request).run before))) :
    beaconsH result.2 = beaconsH before :=
  map_beacons (worldWorkH (effectsH (.inr (.hash (RegistrationInputs.hashBytes request)))))
    (fun digest => .Some (RegistrationAuthenticationShared.digestArray digest)) before result
    (fun actual member => world_beacons _ before actual member)
    (by simpa only [adHashH, bind_pure_comp] using
      (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported))

private theorem front_hash_beacons (pending : RegistrationBoundKeySchedule.PublicAd) :
    FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
      (fun request => StateT.lift (adHashH request)) pending) := by
  intro front before actual supported
  rw [derive_frontend_lift, frontend_lift_run] at supported
  obtain ⟨derived, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  rw [ad_derive_run] at called
  obtain ⟨hashed, hashedSupport, derivedSame⟩ := OracleComp.mem_support_map_peel _ _ called
  exact (congrArg (fun point => beaconsH point.2) same).trans
    ((congrArg (fun point => beaconsH point.2) derivedSame).trans
      (ad_hash_beacons cfg world stop _ before hashed hashedSupport))

private theorem front_finish_beacons (rootValue : PqxdhSecretInputKdf.RootOutput) (current : pqxdh.ServerState)
    (reference : RegistrationNativeSecretWord.Key) (descriptor : RegistrationBoundKeySchedule.PublicInitial) :
    FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service current reference descriptor) := by
  intro front before actual supported
  rw [frontend_finished_run] at supported
  obtain ⟨result, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => beaconsH point.2) same).trans
    (build_service_beacons cfg rootValue world stop current reference descriptor before result called)

private theorem front_occupancy_beacons (rootValue : PqxdhSecretInputKdf.RootOutput)
    (current : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
        (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) current lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error => exact front_pure_beacons _ _
  | div => exact front_pure_beacons _ _
  | ok value => cases value with
    | Err old => exact front_pure_beacons _ _
    | Ok pending =>
      apply front_bind_beacons cells
      · exact front_hash_beacons cfg world stop _
      · intro hashed
        cases hashed with
        | fail error | div => exact front_pure_beacons _ _
        | ok value => cases value with
          | Err old => exact front_pure_beacons _ _
          | Ok descriptor =>
            apply front_bind_beacons cells
            · exact front_lift_beacons _ _ (fun before actual member =>
                platform_beacons cfg.reservePeer before actual
                  (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ member))
            · intro admitted
              cases admitted with
              | false => exact front_pure_beacons _ _
              | true => exact front_finish_beacons cfg world stop rootValue current lookup.ready.reference descriptor

private theorem front_pin_beacons (rootValue : PqxdhSecretInputKdf.RootOutput)
    (current : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
        (fun key => StateT.lift (worldWorkH (effectsH (.inr (.peerPresent key)))))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
        current ready application result) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error | div => exact front_pure_beacons _ _
  | ok selected => cases selected with
    | none => exact front_pure_beacons _ _
    | some pin =>
      dsimp only
      cases found : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin current pin ready application with
      | fail error | div => exact front_pure_beacons _ _
      | ok value => cases value with
        | Err old => exact front_pure_beacons _ _
        | Ok lookup =>
          dsimp only
          split
          · apply front_bind_beacons cells
            · exact front_lift_beacons _ _ (fun before actual member =>
                world_beacons _ before actual (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ member))
            · intro occupied
              exact front_occupancy_beacons cfg world stop rootValue current lookup occupied
          · exact front_pure_beacons _ _

private theorem front_complete_beacons (rootValue : PqxdhSecretInputKdf.RootOutput)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
        (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        service ready application) := by
  intro front before actual supported
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run] at supported
  simp only [pinSelectionH, pure_bind] at supported
  exact front_pin_beacons cfg world stop rootValue front.control ready application
    (.ok (.Some front.pin)) front before actual supported

private theorem front_build_beacons (rootValue : PqxdhSecretInputKdf.RootOutput)
    (handle : Nat) (application : Option (Slice U8)) :
    FrontKeeps (n := n) (source := source) (P := P) (KemSK := KemSK) cells
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
        (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        service handle application) := by
  intro front before actual supported
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at supported
  split at supported
  · simp only [StateT.run_pure, simulateQ_pure] at supported
    exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  · split at supported
    · simp only [StateT.run_pure, simulateQ_pure] at supported
      exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
    · exact front_complete_beacons cfg world stop rootValue _ _ _ before actual supported

/-- Complete actual Build preserves the entire Beacon list on every outcome, including failed takes and applications, while retaining its reached H state and real frontend effects. -/
theorem build_beacons (rootValue : PqxdhSecretInputKdf.RootOutput)
    (handle : Nat) (application : Option (Slice U8))
    (before : StateH n source P KemSK)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        handle application).run before))) :
    beaconsH result.2 = beaconsH before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => beaconsH point.2) same).trans
    ((front_build_beacons cfg world stop rootValue handle application _ _ actual called).trans (beacons_mask before))

end Frontend

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completion_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_schedule_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_schedule_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_service_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_beacons
