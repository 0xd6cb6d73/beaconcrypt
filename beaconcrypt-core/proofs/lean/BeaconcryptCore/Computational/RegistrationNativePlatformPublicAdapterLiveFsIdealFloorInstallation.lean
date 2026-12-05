-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication

/-! The original insertion gate carries its published kernel unchanged into the actual guarded writer. Complete publication and initial-record completion supply their reached kernel carriers and callback floors internally. Local pending positivity remains supplied by the actual Server schedule when Build is assembled. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response)
open RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate (Published)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Encoded : Type}

private theorem rust_origin {B C : Type} (change : B → C)
    (work : RustM (core.result.Result B pqxdh.ServerState)) (result : C)
    (returned : rust change work = ok (.Ok result)) :
    ∃ value, work = ok (.Ok value) ∧ change value = result := by
  cases work with
  | fail error => cases returned
  | div => cases returned
  | ok outcome =>
      cases outcome with
      | Err previous => cases returned
      | Ok value => exact ⟨value, rfl, core.result.Result.Ok.inj (RustM.ok.inj returned)⟩

/-- The actual pure insertion gate retains the published kernel on every successful pending result. -/
theorem begin_kernel (control : pqxdh.ServerState) (publication : Published Kernel Encoded)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending Kernel Encoded)
    (returned : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control publication = ok (.Ok pending)) :
    pending.kernel = publication.kernel := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin at returned
  obtain ⟨original, _, same⟩ := rust_origin
    (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.pending publication.kernel) _ pending returned
  exact (congrArg RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending.kernel same).symm

/-- Actual insertion supplies the reached positive kernel to the guarded Server writer, retaining every refusal and failure reply. -/
theorem install_floor (control : pqxdh.ServerState) (publication : Published Kernel Encoded)
    (positive : 1 ≤ publication.kernel.control.send_sequence.val)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Installation.install control publication).run before)) :
    ServerFloorH result.2.1.1 := by
  unfold Installation.install RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program at reached
  cases begun : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control publication with
  | fail error =>
      simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | div =>
      simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | ok outcome =>
      cases outcome with
      | Err previous =>
          simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | Ok pending =>
          simp only [begun, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨installed, called, returned⟩ := reached
          have pendingPositive : 1 ≤ pending.kernel.control.send_sequence.val := by
            rw [begin_kernel control publication pending begun]
            exact positive
          have installedFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install_word
            _ _ pending.kernel pendingPositive before held installed called
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
          subst result
          exact installedFloor

private theorem after_install (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result (Published Kernel Encoded) pqxdh.ServerState))
    (positive : ∀ publication, outcome = ok (.Ok publication) → 1 ≤ publication.kernel.control.send_sequence.val)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Installation.after control outcome).run before)) : ServerFloorH result.2.1.1 := by
  cases outcome with
  | fail error =>
      simp only [Installation.after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | div =>
      simp only [Installation.after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | ok outcome =>
      cases outcome with
      | Err previous =>
          simp only [Installation.after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | Ok publication => exact install_floor control publication (positive publication rfl) before held result reached

/-- Complete actual publication/insertion derives the reached publication kernel and floor internally from the entered response. -/
theorem publish_install (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (response : Response Kernel)
    (positive : 1 ≤ response.kernel.control.send_sequence.val)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Completion.publishInstall credential writer control response).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [Completion.publishInstall, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨publication, called, continued⟩ := reached
  have publishedFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_floor
    credential writer response before held publication called
  apply after_install control publication.1 ?_ publication.2 publishedFloor result continued
  intro actual successful
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_kernel
    credential writer response before publication called actual successful]
  exact positive

private theorem after_record (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (positive : ∀ response, outcome = some (ok (.Ok response)) → 1 ≤ response.kernel.control.send_sequence.val)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Completion.afterRecord credential writer control outcome).run before)) :
    ServerFloorH result.2.1.1 := by
  cases outcome with
  | none =>
      simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | some outcome =>
      cases outcome with
      | fail error =>
          simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | div =>
          simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | ok outcome =>
          cases outcome with
          | Err previous =>
              simp only [Completion.afterRecord, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact held
          | Ok response =>
              simp only [Completion.afterRecord, StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              exact publish_install credential writer control response (positive response rfl) before held actual called

/-- Actual initial-record completion derives its response kernel and all reached callback floors internally from the supplied local pending kernel. -/
theorem from_initial (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (positive : 1 ≤ value.kernel.control.send_sequence.val)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [Completion.fromInitial, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨record, called, continued⟩ := reached
  have recordFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.word_floor
    decode allocation recordWriter value before held record called
  apply after_record credential writer control record.1 ?_ record.2 recordFloor result continued
  intro response successful
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.word_kernel
    decode allocation recordWriter value before record called response successful]
  exact positive

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.begin_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.begin_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.begin_kernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installKernelWord]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.install_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.install_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.install_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install_word]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.publish_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.publish_install

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.publish_install includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.install_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_kernel]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.from_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.from_initial

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.from_initial includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.publish_install,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.word_kernel]
