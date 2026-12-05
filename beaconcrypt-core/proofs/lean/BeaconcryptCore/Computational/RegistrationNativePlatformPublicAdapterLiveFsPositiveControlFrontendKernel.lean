-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlInstalledKernel
/-! Actual frontend success retains the same service's installed opaque kernel through AD derivation, reservation, one-use token take and reached-state commit. Every earlier failure branch remains in the original computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal post-first-send Server kernel retains both opaque chains and its original two counters at its actual stored peer. -/
def ServerInitialKernelAt (key : U64) (after : StateH n source P KemSK) : Prop :=
  ∃ server peer, serverStoreH after = some server ∧ server.records.server.peers key = some peer ∧
    peer.kernel.control.send_sequence = 1#u64 ∧ peer.kernel.control.receive_sequence = 0#u64 ∧
    peer.kernel.send_chain = (.serverToBeacon, .lineage 1) ∧
    peer.kernel.receive_chain = (.beaconToServer, .lineage 0)

variable {I E Reader Response : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
local notation "cells" => CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
local notation "service" => buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer

/-- The actual successful finished/commit wrapper retains the SAME reached service state and returned key's installed opaque kernel. -/
theorem frontend_finished_kernel (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (key : U64) (response : alloc.vec.Vec U8)
    (front next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before after : StateH n source P KemSK) (rooted : before.1.1.roots reference = .root)
    (supported : ((.ok (some (key, response)), next), after) ∈ support (simulateQ cells
      ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
        control reference initial).run front).run before))) :
    ServerInitialKernelAt key after := by
  rw [frontend_finished_run] at supported
  obtain ⟨⟨outcome, middle⟩, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  cases outcome with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit] at same
      cases same
  | ok result => cases result with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit] at same
        cases same
    | Ok published =>
        have replySame := congrArg (fun point => point.1.1) same
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit,
          RustM.ok.injEq, Option.some.injEq, Prod.mk.injEq] at replySame
        have afterSame : after = middle := congrArg Prod.snd same
        rw [replySame.1, afterSame]
        exact control_build_service_kernel cfg codec direction stop control reference initial published before middle rooted called

omit [AdapterSealPrimitive.Operations] in
private theorem platform_roots {Value : Type}
    (outer : QueryImpl (CellService.Spec + unifSpec) ProbComp) (work : StateT P ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ outer ((platformWorkH work).run before))) :
    result.2.1.1.roots = before.1.1.roots := by
  simp only [platformWorkH, nativeWorkH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, entered, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  obtain ⟨actual, entered, rfl⟩ := OracleComp.mem_support_map_peel _ _ entered
  rfl

/-- Success through the original occupancy/AD/reservation stages reaches the SAME actual finished call and installed kernel. -/
theorem frontend_after_occupancy_kernel (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool)
    (key : U64) (response : alloc.vec.Vec U8)
    (front next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before after : StateH n source P KemSK) (rooted : before.1.1.roots lookup.ready.reference = .root)
    (supported : ((.ok (some (key, response)), next), after) ∈ support (simulateQ cells
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
        (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
        control lookup occupied).run front).run before))) :
    ServerInitialKernelAt key after := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy at supported
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div =>
      simp only [resumed, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
      cases supported
  | ok outcome => cases outcome with
    | Err previous =>
        simp only [resumed, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
        cases supported
    | Ok pending =>
        simp only [resumed, derive_frontend_lift, StateT.run_bind, simulateQ_bind] at supported
        rw [frontend_lift_run, mem_support_bind_iff] at supported
        obtain ⟨actual, hashed, continued⟩ := supported
        obtain ⟨⟨outcome, middle⟩, hashSupport, same⟩ := OracleComp.mem_support_map_peel _ _ hashed
        cases same
        obtain ⟨initial, returned, _candidate, _application, _pin, frame, _store, _image⟩ :=
          ad_derive_supported cells pending before (outcome, middle) hashSupport
        change outcome = .ok (.Ok initial) at returned
        simp only [returned, StateT.run_bind, simulateQ_bind, frontend_lift_run,
          mem_support_bind_iff] at continued
        obtain ⟨reserved, reserveSupport, finished⟩ := continued
        obtain ⟨⟨admitted, reached⟩, called, same⟩ := OracleComp.mem_support_map_peel _ _ reserveSupport
        cases same
        cases admitted with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
              mem_support_pure_iff] at finished
            cases finished
        | true =>
            simp only [↓reduceIte] at finished
            apply frontend_finished_kernel cfg codec direction stop control lookup.ready.reference initial
              key response front next reached after _ finished
            rw [platform_roots cells cfg.reservePeer middle (true, reached) called, frame.roots, rooted]

omit [AdapterSealPrimitive.Operations] in
private theorem lookup_ready (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (same : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application = .ok (.Ok lookup)) :
    lookup.ready = ready := by
  cases allocated : pqxdh.server_next_key_id control with
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, allocated, bind_tc_fail] at same
      cases same
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, allocated, bind_tc_div] at same
      cases same
  | ok result => cases result with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, allocated, bind_tc_ok] at same
        cases same
    | Ok key =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, allocated, bind_tc_ok] at same
        cases same
        rfl

private theorem frontend_after_pin_kernel (control : pqxdh.ServerState)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (pin : session.ServerAuthenticationPin) (key : U64) (response : alloc.vec.Vec U8)
    (front next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before after : StateH n source P KemSK) (rooted : before.1.1.roots ready.reference = .root)
    (supported : ((.ok (some (key, response)), next), after) ∈ support (simulateQ cells
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
        (fun key => StateT.lift (worldWorkH (effectsH (.inr (.peerPresent key)))))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
        control ready application (.ok (.Some pin))).run front).run before))) :
    ServerInitialKernelAt key after := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin at supported
  dsimp only at supported
  cases started : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
  | fail error | div =>
      simp only [started, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
      cases supported
  | ok outcome => cases outcome with
    | Err previous =>
        simp only [started, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
        cases supported
    | Ok lookup =>
        simp only [started] at supported
        split at supported
        · simp only [StateT.run_bind, simulateQ_bind, frontend_lift_run] at supported
          apply frontend_after_occupancy_kernel cfg codec direction stop control lookup
            (((serverStoreH before).bind fun server => server.records.server.peers lookup.keyId).isSome)
            key response front next (buildPresenceAfter before) after _ supported
          rw [(presence_after_fields before).1.roots, lookup_ready control pin ready application lookup started, rooted]
        · simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
          cases supported

/-- The original stored-pin completion retains the installed kernel at its actual successful result and full reached state. -/
theorem frontend_complete_kernel
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (key : U64) (response : alloc.vec.Vec U8)
    (front next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before after : StateH n source P KemSK) (rooted : before.1.1.roots ready.reference = .root)
    (supported : ((.ok (some (key, response)), next), after) ∈ support (simulateQ cells
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
        (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        service ready application).run front).run before))) :
    ServerInitialKernelAt key after := by
  apply frontend_after_pin_kernel cfg codec direction stop front.control ready application front.pin
    key response front next before after rooted
  simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run,
    pinSelectionH, pure_bind] using supported

/-- The original one-use token-zero Build carries the same successful frontend result and installed kernel, after clearing that token. -/
theorem frontend_build_zero_kernel
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (key : U64) (response : alloc.vec.Vec U8)
    (front next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (roster : front.sessions = [some ready])
    (before after : StateH n source P KemSK) (rooted : before.1.1.roots ready.reference = .root)
    (supported : ((.ok (some (key, response)), next), after) ∈ support (simulateQ cells
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
        (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        service 0 (some application)).run front).run before))) :
    ServerInitialKernelAt key after := by
  apply frontend_complete_kernel cfg codec direction stop ready application key response
    {front with sessions := [none]} next before after rooted
  simpa [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, roster] using supported

/-- The complete actual H Build rejoins the SAME reached frontend state and keeps the successful installed opaque kernel through both original masks. -/
theorem build_h_zero_kernel
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (key : U64) (response : alloc.vec.Vec U8) (before after : StateH n source P KemSK)
    (roster : before.1.1.server.sessions = [some ready])
    (rooted : before.1.1.roots ready.reference = .root)
    (supported : (.ok (some (key, response)), after) ∈ support (simulateQ cells
      ((buildH cfg.setup codec cfg.credential
        cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        0 (some application)).run before))) :
    ServerInitialKernelAt key after := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run, simulateQ_map] at supported
  obtain ⟨⟨⟨reply, next⟩, middle⟩, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  have replySame : .ok (some (key, response)) = reply := congrArg Prod.fst same
  have afterSame : after = RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinFrontendH next middle :=
    congrArg Prod.snd same
  rw [← replySame] at called
  have installed := frontend_build_zero_kernel cfg codec direction stop ready application key response
    (frontendPartH (maskNativeH before.1.1).server) next roster
    ((maskNativeH before.1.1, before.1.2), before.2) middle rooted called
  rw [afterSame]
  exact installed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ServerInitialKernelAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ServerInitialKernelAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_finished_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_finished_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_after_occupancy_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_after_occupancy_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_complete_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_complete_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_build_zero_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_build_zero_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_h_zero_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_h_zero_kernel
