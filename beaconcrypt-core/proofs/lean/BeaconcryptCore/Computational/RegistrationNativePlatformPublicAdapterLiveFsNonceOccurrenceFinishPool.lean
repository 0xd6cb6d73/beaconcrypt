-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePoolFrames

/-! The actual Finish provider lifetime is composed on the same full nested state. -/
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

private theorem bm_provider_pure (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact provider_extends_refl _

/-- Actual all-state local provider-lifetime steps lift through the same complete nested run. -/
theorem beacon_provider_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (Component.InitialOpening.BeaconM n source P KemSK))
    (steps : ∀ query owners environment before result,
      result ∈ support ((((implementation query).run owners).run environment).run before) →
      ProviderExtends before.2.1.2.1 result.2.2.1.2.1)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ implementation work).run owners).run environment).run before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value => exact bm_provider_pure value owners environment before result supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨reply, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
    exact provider_extends_trans _ _ _
      (steps query owners environment before (((reply, nextOwners), nextEnvironment), nextBefore) queried)
      (ih reply nextOwners nextEnvironment nextBefore result continued)

private theorem authentication_provider_step (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationAuthenticationExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.authentication setup query owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases query with
  | hash request =>
    simp only [Component.BeaconFinish.authentication, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    have same := congrArg Prod.fst (world_provider_frame _ before.2 actual actualSupported)
    rw [same]
    exact provider_extends_refl _
  | mldsa request => exact bm_provider_pure _ owners environment before result supported
  | ed25519 request => exact bm_provider_pure _ owners environment before result supported

/-- Original response authentication preserves provider lifetime for every real adaptive authentication program. -/
theorem authentication_provider_lifetime (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ (Component.BeaconFinish.authentication setup) work).run owners).run environment).run before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 :=
  beacon_provider_program _ (authentication_provider_step setup) work owners environment before result supported

private theorem rejected_provider {B : Type} (owner : Owner source) (reply : B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((B × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.rejectedBase owner reply owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  simp only [Component.BeaconFinish.rejectedBase, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have same := congrArg Prod.fst (world_provider_frame _ before.2 actual actualSupported)
  rw [same]
  exact provider_extends_refl _

private theorem payload_provider (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) (before : State n source P KemSK)
    (result : core.option.Option (Slice U8) × State n source P KemSK)
    (supported : result ∈ support ((Component.InitialOpening.payloadMaskedWord material prepared payload context).run before)) :
    result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.InitialOpening.payloadMaskedWord, Component.finishNative, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  change actual ∈ support ((RegistrationAuthenticationShared.openedBytes <$>
    worldWork (Component.InitialOpening.payloadWorld material prepared payload context)).run before) at actualSupported
  rw [StateT.run_map] at actualSupported
  simp only [support_map] at actualSupported
  obtain ⟨inner, innerSupported, rfl⟩ := actualSupported
  exact congrArg Prod.fst (native_provider_frame _ before inner innerSupported)

private theorem payload_suffix_provider
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.InitialOpening.payloadSuffix ready send receive next material context owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  simp only [Component.InitialOpening.payloadSuffix, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have same := payload_provider material 1#u64 ready.applicationCiphertext context before.2 actual actualSupported
  rw [same]
  exact provider_extends_refl _


private theorem cell_provider (kdf : FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.InitialOpening.cellOpening kdf ready context owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  unfold Component.InitialOpening.cellOpening at supported
  split at supported
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  next first second _ =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨derived, _, supported⟩ := supported
    exact payload_suffix_provider ready second first derived.1 derived.2 context owners environment before result supported

private theorem opening_provider (kdf : FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.InitialOpening.initialOpening kdf ready owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  unfold Component.InitialOpening.initialOpening at supported
  split at supported
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  next context _ =>
    unfold Component.InitialOpening.kdfOpening at supported
    exact cell_provider kdf ready context owners _ before result supported

private theorem install_provider (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconInstallBase owner shell kernel owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  simp only [Component.BeaconFinish.beaconInstallBase, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  simp only [Component.BeaconFinish.beaconInstallWord, StateT.run, support_pure, Set.mem_singleton_iff] at actualSupported
  subst actual
  exact provider_extends_refl _

private theorem suffix_provider (index : Nat) (owner : Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.installSuffix index owner completed copied installed owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases installed with
  | false => exact rejected_provider owner _ owners environment before result supported
  | true =>
    change result ∈ support ((((Component.BeaconFinish.installSuffix index owner completed copied true).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.installSuffix, ite_true, StateT.run_map, support_map] at supported
    obtain ⟨original, phaseSupported, rfl⟩ := supported
    change original ∈ support (Component.BeaconFinish.phaseBase index
      (.established ⟨completed.control, completed.binding, completed.application⟩) owners environment before) at phaseSupported
    rw [phaseBase_full] at phaseSupported
    simp only [support_pure, Set.mem_singleton_iff] at phaseSupported
    subst original
    exact provider_extends_refl _

private theorem continuation_provider (index : Nat) (owner : Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.installContinuation index owner completed owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases copiedResult : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
    simp only [Component.BeaconFinish.installContinuation, copiedResult] at supported
    subst result
    exact provider_extends_refl _
  | div =>
    simp only [Component.BeaconFinish.installContinuation, copiedResult] at supported
    subst result
    exact provider_extends_refl _
  | ok copied =>
    simp only [Component.BeaconFinish.installContinuation, copiedResult] at supported
    change result ∈ support ((((do
      let installed ← Component.BeaconFinish.beaconInstallBase owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
      Component.BeaconFinish.installSuffix index owner completed copied installed).run owners).run environment).run before) at supported
    simp only [StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨installed, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
    exact provider_extends_trans _ _ _ (install_provider _ _ _ owners environment before _ queried)
      (suffix_provider index owner completed copied installed nextOwners nextEnvironment nextBefore result continued)

private theorem after_opening_provider (index : Nat) (owner : Owner source)
    (opened : RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.afterOpening index owner opened owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases opened with
  | fail error => exact rejected_provider owner _ owners environment before result supported
  | div => exact rejected_provider owner _ owners environment before result supported
  | ok reply =>
    cases reply with
    | Err error => exact rejected_provider owner _ owners environment before result supported
    | Ok completed => exact continuation_provider index owner completed owners environment before result supported

/-- Every original post/open/install/refusal path preserves the actual full provider lifetime. -/
theorem finish_post_provider_lifetime (kdf : FixedHkdfSha512NoSaltSource) (index : Nat)
    (owner : Owner source) (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.post kdf index owner ready owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases ready with
  | fail error => exact rejected_provider owner _ owners environment before result supported
  | div => exact rejected_provider owner _ owners environment before result supported
  | ok reply =>
    cases reply with
    | none => exact rejected_provider owner _ owners environment before result supported
    | some value =>
      change result ∈ support ((((do
        let opened ← Component.InitialOpening.initialOpening kdf value
        Component.BeaconFinish.afterOpening index owner opened).run owners).run environment).run before) at supported
      simp only [StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨⟨⟨opened, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
      exact provider_extends_trans _ _ _ (opening_provider kdf value owners environment before _ queried)
        (after_opening_provider index owner opened nextOwners nextEnvironment nextBefore result continued)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_provider_lifetime

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_provider_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.native_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseBase_full]
