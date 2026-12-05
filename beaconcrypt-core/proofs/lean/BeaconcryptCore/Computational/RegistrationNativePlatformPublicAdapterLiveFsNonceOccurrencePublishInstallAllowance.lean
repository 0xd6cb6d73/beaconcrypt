-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePublicationAllowance

/-! The actual publication/install suffix retains its supplied kernel and adds at most that kernel's sending potential to the same reached physical tables. All original insertion, Rust failure and refusal branches remain present. The full birth/initial/suffix and total one-use joins remain internal downstream obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate (Published)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E Encoded : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Any successful actual publication carries exactly its same input kernel, independently of every signing/writer outcome. -/
theorem publication_success_kernel (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (Published K (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Publication.publish credential writer pending).run before))
    (published : Published K (alloc.vec.Vec U8)) (success : result.1 = .ok (.Ok published)) :
    published.kernel = pending.kernel := by
  simp only [Publication.publish, RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program,
    StateT.run_map, support_map] at supported
  obtain ⟨⟨outcome, reached⟩, _, rfl⟩ := supported
  cases outcome with
  | fail error => cases success
  | div => cases success
  | ok outcome => cases outcome with
    | Err previous => cases success
    | Ok value =>
      cases success
      rfl

private theorem install_begin_same_kernel (control : pqxdh.ServerState)
    (published : Published Kernel Encoded)
    (reached : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending Kernel Encoded)
    (entered : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published = .ok (.Ok reached)) :
    reached.kernel = published.kernel := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin at entered
  cases actual : peer.begin_peer_insert control
    (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) published) with
  | fail error => simp only [actual, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust] at entered; cases entered
  | div => simp only [actual, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust] at entered; cases entered
  | ok outcome => cases outcome with
    | Err previous => simp only [actual, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust] at entered; cases entered
    | Ok value =>
      simp only [actual, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust] at entered
      cases entered
      rfl

private theorem install_word_allowance (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : Kernel) (before : State n source P KemSK) (result : Bool × State n source P KemSK)
    (supported : result ∈ support ((installKernelWord keyId binding kernel).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal kernel.send_chain := by
  simp only [installKernelWord, StateT.run] at supported
  subst result
  exact install_server_allowance direction ordinal keyId binding kernel before.1.1.server.world.world

private theorem installation_allowance (control : pqxdh.ServerState) (published : Published Kernel Encoded)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Installation.install control published).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal published.kernel.send_chain := by
  unfold Installation.install RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program at supported
  cases entered : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error =>
    simp only [entered, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_add_right _ _
  | div =>
    simp only [entered, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_add_right _ _
  | ok outcome => cases outcome with
    | Err previous =>
      simp only [entered, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact Nat.le_add_right _ _
    | Ok reached =>
      simp only [entered, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, queried, continued⟩ := supported
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      have paid := install_word_allowance direction ordinal reached.binding.assigned_key_id
        (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding) reached.kernel before actual queried
      rw [install_begin_same_kernel control published reached entered] at paid
      exact paid

/-- The actual insertion controller adds at most its same supplied kernel potential, through every original guard. -/
theorem compiled_installation_allowance (control : pqxdh.ServerState) (published : Published Kernel Encoded)
    (before : State n source P KemSK) (counter : Nat)
    (result : (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Installation.install control published).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal published.kernel.send_chain :=
  installation_allowance direction ordinal control published before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

private theorem after_install_allowance (control : pqxdh.ServerState) (kernel : Kernel)
    (outcome : RustM (core.result.Result (Published Kernel Encoded) pqxdh.ServerState))
    (same : ∀ published, outcome = .ok (.Ok published) → published.kernel = kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Installation.after control outcome).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal kernel.send_chain := by
  cases outcome with
  | fail error =>
    simp only [Installation.after] at supported
    subst result
    exact Nat.le_add_right _ _
  | div =>
    simp only [Installation.after] at supported
    subst result
    exact Nat.le_add_right _ _
  | ok outcome => cases outcome with
    | Err previous =>
      simp only [Installation.after] at supported
      subst result
      exact Nat.le_add_right _ _
    | Ok published =>
      have paid := installation_allowance direction ordinal control published before result supported
      rw [same published rfl] at paid
      exact paid

/-- Actual publication and installation are joined on one supported full execution, with its SAME kernel and reached state. -/
theorem publish_install_allowance (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (supported : result ∈ support ((Completion.publishInstall credential writer control response).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal response.kernel.send_chain := by
  simp only [Completion.publishInstall, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, reached⟩, queried, continued⟩ := supported
  have frame := publication_physical_frame credential writer response before (outcome, reached) queried
  have allowance := record_allowance_frame direction ordinal before.1.1.server.world.world reached.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  have paid := after_install_allowance direction ordinal control response.kernel outcome
    (fun published success => publication_success_kernel credential writer response before (outcome, reached) queried published success)
    reached result continued
  rw [allowance] at paid
  exact paid

/-- The same entire compiled publication/install result adds at most the potential of its original response kernel. -/
theorem compiled_publish_install_allowance (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (counter : Nat)
    (result : (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Completion.publishInstall credential writer control response).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal response.kernel.send_chain :=
  publish_install_allowance direction ordinal credential writer control response before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_success_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_success_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_installation_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_installation_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publish_install_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publish_install_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_success_kernel excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_installation_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_server_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_success_kernel, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publication_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_publish_install_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.publish_install_allowance]
