-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformSdkFinishDictionaries
import BeaconcryptCore.Computational.RegistrationNativePlatformRawFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPackedState
/-! The current Finish dictionary's literal initial/ratchet replies establish the same source-root post-sequence-one Beacon kernel. Trusted hash and other source effects remain arbitrary actual supported effects; this is a functional birth fact, with no whole-run replacement or static writer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth
open BeaconcryptCore.Refinement
private theorem support_project {S A Q D : Type} {spec : OracleSpec Q} {target : OracleSpec D}
    (actual : QueryImpl spec (StateT S ProbComp)) (model : QueryImpl spec (OracleComp target))
    (queries : ∀ query before result, result ∈ support ((actual query).run before) → result.1 ∈ support (model query))
    (work : OracleComp spec A) (before : S) (result : A × S)
    (supported : result ∈ support ((simulateQ actual work).run before)) : result.1 ∈ support (simulateQ model work) := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported ⊢
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported ⊢
    obtain ⟨reply, called, continued⟩ := supported
    exact ⟨reply.1, queries query before reply called, ih reply.1 reply.2 result continued⟩
variable {n : Nat} {I KemSK S : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT S ProbComp))
variable (erased : commitment.CommitmentTranscript)
include erased in
private theorem actual_query (query : RegistrationRecordPrimitives.Spec.Domain) (before : S)
    (result : RegistrationRecordPrimitives.Spec.Range query × S)
    (supported : result ∈ support ((RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted query).run before)) :
    result.1 ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.raw setup.source ∘ₛ RegistrationRawReceiveBridge.nativeAdapter) query) := by
  have leaves := RegistrationNativePlatformSdkFinishDictionaries.record_leaves setup wire trusted erased
  cases query with
  | initialKdf request =>
    rw [leaves.initial] at supported
    simp only [RegistrationNativePlatformSdkFinishDictionaries.primitives, map_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    simp only [QueryImpl.apply_compose, RegistrationRawReceiveBridge.nativeAdapter, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.raw, mem_support_pure_iff]
  | ratchetKdf request =>
    rw [leaves.kdf] at supported
    simp only [RegistrationNativePlatformSdkFinishDictionaries.primitives, map_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    simp only [QueryImpl.apply_compose, RegistrationRawReceiveBridge.nativeAdapter, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.raw, pure_bind, mem_support_pure_iff]
  | rootKdf request | adHash request | hash request | openAead request | «seal» request | write request =>
    simp only [QueryImpl.apply_compose, RegistrationRawReceiveBridge.nativeAdapter, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.raw]
    exact mem_support_query _ _

include erased in
/-- Every supported current Finish first-record success is born at the exact reached agreement root and its actual complementary post-sequence-one handle kernel. -/
theorem source_initial (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (began : registration.begin_beacon_completion agreed = .ok initial)
    (completed : registration.CompletedBeacon) (before after : S)
    (supported : (.ok (.Ok completed), after) ∈ support
      ((simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
        (RegistrationBeaconRecordExecutor.fromInitial initial)).run before)) :
    RawCtxSourceChainHandles.nativeKernel setup.source id <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon agreed.root = .ok completed.kernel := by
  let root := RawCtxSelectedQueryTrace.rootVector agreed.root
  let descriptor : RegistrationBeaconBoundSource.PublicAgreement := ⟨agreed.candidate, agreed.binding, agreed.application_ciphertext⟩
  have agreementEq : RegistrationBeaconBoundSource.atRoot descriptor root = agreed := by
    change {agreed with root := RawCtxFreshChainCut.concreteChain root} = agreed
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector]
  have actual : (.ok (.Ok completed), after) ∈ support
      ((simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
        (RegistrationBeaconRecordExecutor.begin agreed)).run before) := by
    simpa only [RegistrationBeaconRecordExecutor.begin, began, RegistrationBeaconRecordExecutor.continueWith] using supported
  rw [← agreementEq] at actual
  have possible := support_project (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
    (RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.raw setup.source ∘ₛ RegistrationRawReceiveBridge.nativeAdapter)
    (actual_query setup wire trusted erased) (RegistrationBeaconRecordExecutor.begin (RegistrationBeaconBoundSource.atRoot descriptor root))
    before (.ok (.Ok completed), after) actual
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.source_factor setup.source erased.bytes descriptor root,
    RegistrationBeaconSeed.labelled_program] at possible
  have kernel := RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth.program_kernel setup.source descriptor
    (PqxdhServerAuthKeySchedule.fromRoot setup.source root) completed possible
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.root_kernel setup.source root
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector] at native
  exact native.trans (congrArg RustM.ok kernel.symm)

/-- The same source-root birth holds with arbitrary nested physical and external-platform state, including their exact reached effects. -/
theorem source_initial_nested {T P : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT T (StateT P ProbComp)))
    (erased : commitment.CommitmentTranscript) (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (began : registration.begin_beacon_completion agreed = .ok initial)
    (completed : registration.CompletedBeacon) (before after : T) (previous next : P)
    (supported : ((.ok (.Ok completed), after), next) ∈ support
      (((simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
        (RegistrationBeaconRecordExecutor.fromInitial initial)).run before).run previous)) :
    RawCtxSourceChainHandles.nativeKernel setup.source id <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon agreed.root = .ok completed.kernel := by
  have packed : (.ok (.Ok completed), (after, next)) ∈ support
      ((RegistrationNativePlatformPackedState.pack
        (simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
          (RegistrationBeaconRecordExecutor.fromInitial initial))).run (before, previous)) :=
    (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr supported
  rw [RegistrationNativePlatformPackedState.simulate_pack] at packed
  have actual : (fun query => RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted query)) =
      RegistrationNativePlatformSdkFinishDictionaries.record setup wire
        (fun query => RegistrationNativePlatformPackedState.pack (trusted query)) := by
    funext query
    exact RegistrationNativePlatformPackedState.simulate_pack trusted (RegistrationNativeRecordJournal.core setup wire query)
  rw [actual] at packed
  exact source_initial setup wire (fun query => RegistrationNativePlatformPackedState.pack (trusted query)) erased
    agreed initial began completed (before, previous) (after, next) packed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth.source_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth.source_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth.source_initial_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth.source_initial_nested
