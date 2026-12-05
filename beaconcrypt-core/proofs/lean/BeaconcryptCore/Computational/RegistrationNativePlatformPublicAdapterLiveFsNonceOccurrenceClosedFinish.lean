-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceClosedCommands

/-! The actual Finish authentication, opening, copy, installation and refusal computations preserve the internal post-consumption closed session condition. Complete nested owners, environment, observations and lower state stay associated with the real returned reply; no caller frame, freshness or success premise is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open PqxdhJointKdfGame PqxdhRecordLiftInterface
open PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Actual lower World work supplies its same-session/provider frame internally for the local invariant. -/
theorem world_atom_sessions_closed (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) : AtomSessionsClosed result.2 := by
  have framed := world_session_provider_frame work before result supported
  exact atom_sessions_closed_frame before result.2 held framed.1 framed.2

private theorem bm_session_pure_closed (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact held

/-- Actual all-state local session-invariant steps lift through the same complete nested run. -/
theorem beacon_closed_session_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (Component.InitialOpening.BeaconM n source P KemSK))
    (steps : ∀ query owners environment before, AtomSessionsClosed before.2 → ∀ result,
      result ∈ support ((((implementation query).run owners).run environment).run before) →
      AtomSessionsClosed result.2.2)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ implementation work).run owners).run environment).run before)) :
    AtomSessionsClosed result.2.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value => exact bm_session_pure_closed value owners environment before held result supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨reply, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
    exact ih reply nextOwners nextEnvironment nextBefore
      (steps query owners environment before held (((reply, nextOwners), nextEnvironment), nextBefore) queried) result continued

private theorem authentication_session_step_closed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RegistrationAuthenticationExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.authentication setup query owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  cases query with
  | hash request =>
    simp only [Component.BeaconFinish.authentication, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact world_query_atom_sessions_closed _ before.2 held actual actualSupported
  | mldsa request => exact bm_session_pure_closed _ owners environment before held result supported
  | ed25519 request => exact bm_session_pure_closed _ owners environment before held result supported

/-- Original response authentication preserves session invariant for every real adaptive authentication program. -/
theorem beacon_authentication_atom_sessions_closed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ (Component.BeaconFinish.authentication setup) work).run owners).run environment).run before)) :
    AtomSessionsClosed result.2.2 :=
  beacon_closed_session_program _ (authentication_session_step_closed setup) work owners environment before held result supported

private theorem rejected_session_closed {B : Type} (owner : Owner source) (reply : B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((B × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.rejectedBase owner reply owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  simp only [Component.BeaconFinish.rejectedBase, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_query_atom_sessions_closed _ before.2 held actual actualSupported

private theorem payload_session_closed (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : core.option.Option (Slice U8) × State n source P KemSK)
    (supported : result ∈ support ((Component.InitialOpening.payloadMaskedWord material prepared payload context).run before)) :
    AtomSessionsClosed result.2 := by
  simp only [Component.InitialOpening.payloadMaskedWord, Component.finishNative, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  change actual ∈ support ((RegistrationAuthenticationShared.openedBytes <$>
    worldWork (Component.InitialOpening.payloadWorld material prepared payload context)).run before) at actualSupported
  rw [StateT.run_map] at actualSupported
  simp only [support_map] at actualSupported
  obtain ⟨inner, innerSupported, rfl⟩ := actualSupported
  exact world_atom_sessions_closed _ before held inner innerSupported

private theorem payload_suffix_session_closed
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.InitialOpening.payloadSuffix ready send receive next material context owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  simp only [Component.InitialOpening.payloadSuffix, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact payload_session_closed material 1#u64 ready.applicationCiphertext context before.2 held actual actualSupported


private theorem cell_session_closed (kdf : FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.InitialOpening.cellOpening kdf ready context owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  unfold Component.InitialOpening.cellOpening at supported
  split at supported
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  next first second _ =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨derived, _, supported⟩ := supported
    exact payload_suffix_session_closed ready second first derived.1 derived.2 context owners environment before held result supported

private theorem opening_session_closed (kdf : FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.InitialOpening.initialOpening kdf ready owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  unfold Component.InitialOpening.initialOpening at supported
  split at supported
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  next context _ =>
    unfold Component.InitialOpening.kdfOpening at supported
    exact cell_session_closed kdf ready context owners _ before held result supported

private theorem install_session_closed (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconInstallBase owner shell kernel owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  simp only [Component.BeaconFinish.beaconInstallBase, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  simp only [Component.BeaconFinish.beaconInstallWord, StateT.run, support_pure, Set.mem_singleton_iff] at actualSupported
  subst actual
  exact held

private theorem suffix_session_closed (index : Nat) (owner : Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.installSuffix index owner completed copied installed owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  cases installed with
  | false => exact rejected_session_closed owner _ owners environment before held result supported
  | true =>
    change result ∈ support ((((Component.BeaconFinish.installSuffix index owner completed copied true).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.installSuffix, ite_true, StateT.run_map, support_map] at supported
    obtain ⟨original, phaseSupported, rfl⟩ := supported
    change original ∈ support (Component.BeaconFinish.phaseBase index
      (.established ⟨completed.control, completed.binding, completed.application⟩) owners environment before) at phaseSupported
    rw [phaseBase_full] at phaseSupported
    simp only [support_pure, Set.mem_singleton_iff] at phaseSupported
    subst original
    exact held

private theorem continuation_session_closed (index : Nat) (owner : Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.installContinuation index owner completed owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  cases copiedResult : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
    simp only [Component.BeaconFinish.installContinuation, copiedResult] at supported
    subst result
    exact held
  | div =>
    simp only [Component.BeaconFinish.installContinuation, copiedResult] at supported
    subst result
    exact held
  | ok copied =>
    simp only [Component.BeaconFinish.installContinuation, copiedResult] at supported
    change result ∈ support ((((do
      let installed ← Component.BeaconFinish.beaconInstallBase owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
      Component.BeaconFinish.installSuffix index owner completed copied installed).run owners).run environment).run before) at supported
    simp only [StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨installed, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
    exact suffix_session_closed index owner completed copied installed nextOwners nextEnvironment nextBefore
      (install_session_closed _ _ _ owners environment before held _ queried) result continued

private theorem after_opening_session_closed (index : Nat) (owner : Owner source)
    (opened : RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.afterOpening index owner opened owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  cases opened with
  | fail error => exact rejected_session_closed owner _ owners environment before held result supported
  | div => exact rejected_session_closed owner _ owners environment before held result supported
  | ok reply =>
    cases reply with
    | Err error => exact rejected_session_closed owner _ owners environment before held result supported
    | Ok completed => exact continuation_session_closed index owner completed owners environment before held result supported

/-- Every original post/open/install/refusal path preserves the actual full session invariant. -/
theorem finish_post_atom_sessions_closed (kdf : FixedHkdfSha512NoSaltSource) (index : Nat)
    (owner : Owner source) (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.post kdf index owner ready owners environment before)) :
    AtomSessionsClosed result.2.2 := by
  cases ready with
  | fail error => exact rejected_session_closed owner _ owners environment before held result supported
  | div => exact rejected_session_closed owner _ owners environment before held result supported
  | ok reply =>
    cases reply with
    | none => exact rejected_session_closed owner _ owners environment before held result supported
    | some value =>
      change result ∈ support ((((do
        let opened ← Component.InitialOpening.initialOpening kdf value
        Component.BeaconFinish.afterOpening index owner opened).run owners).run environment).run before) at supported
      simp only [StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨⟨⟨opened, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
      exact after_opening_session_closed index owner opened nextOwners nextEnvironment nextBefore
        (opening_session_closed kdf value owners environment before held _ queried) result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_closed_session_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_closed_session_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_authentication_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_authentication_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_atom_sessions_closed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_closed_session_program includes [support_pure]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_authentication_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_closed_session_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_full]
