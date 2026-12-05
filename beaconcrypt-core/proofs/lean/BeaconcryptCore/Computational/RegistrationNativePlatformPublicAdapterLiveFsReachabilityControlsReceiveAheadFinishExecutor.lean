-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen
import BeaconcryptCore.Computational.RegistrationBoundSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel
/-! The completed Beacon record of the actual source Beacon record executor. For every agreement capability, every source, writer and state, and every reached outcome, a successful completion is exactly the record-bridge completion of the capability: its kernel is the source-derived Beacon seed kernel of the capability's root, its control carries the capability's Server binding, and its session binding carries the capability's associated data. The seed kernel is built by the counter constructor, so it is structurally valid with an empty skipped-key cache. These are statements about the actual executor and add no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor

private theorem capability_root (capability : agreement.BeaconAgreement) :
    capability = RegistrationBeaconBoundSource.atRoot
      ⟨capability.candidate, capability.binding, capability.application_ciphertext⟩
      (RegistrationBoundSource.rootValue capability.root.bytes) := by
  cases capability with
  | mk candidate binding root application =>
    simp only [RegistrationBeaconBoundSource.atRoot, RegistrationBoundSource.root_value_array]

private theorem observation_completed (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (reply : core.option.Option RawCtxWholeOwner.Decrypted) (completed : registration.CompletedBeacon)
    (observed : RegistrationBeaconBoundSource.observe descriptor kernel reply = .ok (.Ok completed)) :
    completed.kernel = kernel ∧ completed.control.server_binding = descriptor.candidate.server_binding ∧
      completed.binding.associated_data = descriptor.binding.associated_data := by
  unfold RegistrationBeaconBoundSource.observe RegistrationRawReceiveBridge.finishAdmission at observed
  cases reply with
  | none => simp only [RustM.ok.injEq, reduceCtorEq] at observed
  | some opened =>
    dsimp only at observed
    split at observed
    · simp only [RustM.ok.injEq, reduceCtorEq] at observed
    · split_ifs at observed
      · simp only [RustM.ok.injEq, core.result.Result.Ok.injEq] at observed
        subst observed
        exact ⟨rfl, rfl, rfl⟩
      · simp only [RustM.ok.injEq, reduceCtorEq] at observed

/-- Every successful outcome of the actual source Beacon record executor completes with the capability's seed kernel, Server binding and associated data. -/
theorem executor_completed {Auxiliary : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (capability : agreement.BeaconAgreement)
    (state : Auxiliary × CtxRomAuth.CtxRO.QueryCache)
    (result : RustM RegistrationBeaconRecordExecutor.Result × (Auxiliary × CtxRomAuth.CtxRO.QueryCache))
    (supported : result ∈ support ((RegistrationBeaconRecordExecutor.execute (Auxiliary := Auxiliary) source writer capability).run state))
    (completed : registration.CompletedBeacon) (succeeded : result.1 = .ok (.Ok completed)) :
    (∃ seed, completed.kernel = PqxdhRecordLiftWorld.kernel .beacon seed) ∧
      completed.control.server_binding = capability.candidate.server_binding ∧
      completed.binding.associated_data = capability.binding.associated_data := by
  rw [capability_root capability, RegistrationBeaconBoundSource.source_factor source writer
    (Std.Array.repeat 227#usize 0#u8), RegistrationBeaconSeed.program_source] at supported
  unfold RegistrationBeaconSeed.program at supported
  split_ifs at supported
  · rw [simulateQ_map, StateT.run_map, support_map] at supported
    obtain ⟨inner, _called, rfl⟩ := supported
    obtain ⟨kernel, server, associated⟩ := observation_completed _ _ _ completed succeeded
    exact ⟨⟨_, kernel⟩, server, associated⟩
  · rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    rw [supported] at succeeded
    simp only [RustM.ok.injEq, reduceCtorEq] at succeeded

/-- Every successful outcome of the actual source Beacon record executor completes with a structurally valid kernel whose skipped-key cache is empty. -/
theorem executor_valid {Auxiliary : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (capability : agreement.BeaconAgreement)
    (state : Auxiliary × CtxRomAuth.CtxRO.QueryCache)
    (result : RustM RegistrationBeaconRecordExecutor.Result × (Auxiliary × CtxRomAuth.CtxRO.QueryCache))
    (supported : result ∈ support ((RegistrationBeaconRecordExecutor.execute (Auxiliary := Auxiliary) source writer capability).run state))
    (completed : registration.CompletedBeacon) (succeeded : result.1 = .ok (.Ok completed)) :
    ratchet.refined.ValidRefined completed.kernel.refined ∧ completed.kernel.refined.control.receive_cache.len.val = 0 := by
  obtain ⟨⟨seed, kernel⟩, _, _⟩ := executor_completed source writer capability state result supported completed succeeded
  rw [kernel]
  exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel.kernel_valid .beacon seed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishExecutor.executor_valid
