-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkRecordBackend
import BeaconcryptCore.Computational.RawCtxChainReceiveBounds
import BeaconcryptCore.Computational.RawCtxChainSend

/-! Literal raw opening/sealing callbacks and generic BOTH-chain control retain actual queries, failure branches and complete changing state. Selective source caps are explicitly combined before the real backend is counted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}

private theorem one_query_bound {ι : Type} {spec : OracleSpec ι} (query : spec.Domain) :
    (liftM (spec.query query) : OracleComp spec (spec.Range query)).IsTotalQueryBound 1 := by
  exact (isQueryBound_query_iff query 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)

private theorem open_input_queries (input : RawCtxWholeOwner.OpenInput) :
    (RawCtxSourceOpen.openInput input).IsTotalQueryBound 2 := by
  have bounds := RawCtxSourceOpen.openInput_bounds input
  apply split_query_cost (fun query => query.isLeft = true) (RawCtxSourceOpen.openInput input) 1 1 bounds.1
  exact IsQueryBoundP.of_imp (fun query notLeft => by cases query <;> simp_all) bounds.2

private theorem seal_input_queries (input : RawCtxSourceSend.SealInput) :
    (RawCtxSourceSeal.sealInput input).IsTotalQueryBound 3 := by
  simp only [RawCtxSourceSeal.sealInput]
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 2) (one_query_bound _)
  intro sealed
  cases sealed with
  | none => trivial
  | some result =>
    rcases result with ⟨body, tag⟩
    dsimp only
    split_ifs
    · apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 1) (one_query_bound _)
      intro digest
      cases digest with
      | none => trivial
      | some commitment => exact one_query_bound _
    · trivial
    · trivial

private theorem receive_adapter_queries (query : RawCtxWholeOwner.PrimitiveSpec.Domain) :
    (RawCtxMixedOwner.receiveAdapter query).IsTotalQueryBound 2 := by
  cases query with
  | inl request =>
    simp only [RawCtxMixedOwner.receiveAdapter, QueryImpl.compose, RawCtxSourceOpen.nativeAdapter,
      simulateQ_spec_query, RawCtxMixedOwner.receiveLift]
    exact (one_query_bound _).mono (by decide)
  | inr input =>
    have first := (open_input_queries input).simulateQ_of_step (impl := RawCtxSourceOpen.openLift) (fun query => by
      dsimp only [RawCtxSourceOpen.openLift]
      exact one_query_bound _)
    exact first.simulateQ_of_step (impl := RawCtxMixedOwner.receiveLift) (fun query => by
      rcases query with request | (bytes | input) <;> dsimp only [RawCtxMixedOwner.receiveLift]
      all_goals exact one_query_bound _)

private theorem send_adapter_queries (query : RawCtxSourceSend.PrimitiveSpec.Domain) :
    (RawCtxMixedOwner.sendAdapter query).IsTotalQueryBound 3 := by
  cases query with
  | inl request =>
    simp only [RawCtxMixedOwner.sendAdapter, QueryImpl.compose, RawCtxSourceSeal.nativeAdapter,
      simulateQ_spec_query, RawCtxMixedOwner.sendLift]
    exact (one_query_bound _).mono (by decide)
  | inr input =>
    have first := (seal_input_queries input).simulateQ_of_step (impl := RawCtxSourceSeal.sealLift) (fun query => by
      dsimp only [RawCtxSourceSeal.sealLift]
      exact one_query_bound _)
    exact first.simulateQ_of_step (impl := RawCtxMixedOwner.sendLift) (fun query => by
      rcases query with request | (input | (bytes | frame)) <;> dsimp only [RawCtxMixedOwner.sendLift]
      all_goals exact one_query_bound _)

private theorem receive_source_queries
    (query : (RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain) :
    (simulateQ RawCtxMixedOwner.receiveAdapter (RawCtxWholeOwner.adapter query)).IsTotalQueryBound 2 := by
  have bounded : (RawCtxWholeOwner.adapter query).IsTotalQueryBound 1 := by
    cases query with
    | inl request => exact one_query_bound _
    | inr pending =>
      simp only [RawCtxWholeOwner.adapter]
      split
      · trivial
      · apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0) (one_query_bound _)
        intro reply
        trivial
  exact bounded.simulateQ_of_step_le receive_adapter_queries

private theorem send_source_queries
    (query : (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain) :
    (simulateQ RawCtxMixedOwner.sendAdapter (RawCtxSourceSend.adapter query)).IsTotalQueryBound 3 := by
  have bounded : (RawCtxSourceSend.adapter query).IsTotalQueryBound 1 := by
    cases query with
    | inl request => exact one_query_bound _
    | inr pending =>
      simp only [RawCtxSourceSend.adapter]
      apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0) (one_query_bound _)
      intro reply
      trivial
  exact bounded.simulateQ_of_step_le send_adapter_queries

/-- The actual raw opening callback retains its optional result and full native/platform/frame state. -/
theorem record_receive_native_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (query : (RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    (((receiveNative (nativeBackendH setup codec reserve) query).run primitive).run before).IsTotalQueryBound
      (3 * recordBackendCost caps) := by
  change (((simulateQ ((nativeBackendH setup codec reserve) ∘ₛ RawCtxMixedOwner.receiveAdapter)
    (RawCtxWholeOwner.adapter query)).run primitive).run before).IsTotalQueryBound (3 * recordBackendCost caps)
  rw [QueryImpl.simulateQ_compose]
  exact nested_program_cost (nativeBackendH setup codec reserve)
    (simulateQ RawCtxMixedOwner.receiveAdapter (RawCtxWholeOwner.adapter query)) 3 (recordBackendCost caps)
    ((receive_source_queries query).mono (by decide))
    (fun current state platform => record_backend_cost setup codec reserve caps bytesBound current state platform) primitive before

/-- The actual raw sealing callback keeps AEAD-before-width refusal, hash and reached writer effects. -/
theorem record_send_native_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (query : (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    (((sendNative (nativeBackendH setup codec reserve) query).run primitive).run before).IsTotalQueryBound
      (3 * recordBackendCost caps) := by
  change (((simulateQ ((nativeBackendH setup codec reserve) ∘ₛ RawCtxMixedOwner.sendAdapter)
    (RawCtxSourceSend.adapter query)).run primitive).run before).IsTotalQueryBound (3 * recordBackendCost caps)
  rw [QueryImpl.simulateQ_compose]
  exact nested_program_cost (nativeBackendH setup codec reserve)
    (simulateQ RawCtxMixedOwner.sendAdapter (RawCtxSourceSend.adapter query)) 3 (recordBackendCost caps)
    (send_source_queries query)
    (fun current state platform => record_backend_cost setup codec reserve caps bytesBound current state platform) primitive before

/-- Both actual receive-label branches keep the complete primitive/platform/frame state. -/
theorem record_receive_labels_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (query : (RawCtxChainReceive.ReceiveSpec ChainH ChainH RatchetMaterial
      RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    (((receiveLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve) query).run primitive).run before).IsTotalQueryBound
      (3 * recordBackendCost caps) := by
  cases query with
  | inl chain => exact (record_derive_cost chain primitive before).mono (by unfold recordBackendCost; omega)
  | inr pending =>
    exact record_receive_native_cost setup codec reserve caps bytesBound
      (.inr (RawCtxInterpretedOpening.toNative (RawCtxChainInterpretation.mapOpeningChains
        (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending))) primitive before

/-- Both actual send-label branches retain the reached writer result, counter and frame journal. -/
theorem record_send_labels_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (query : (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial
      RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    (((sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve) query).run primitive).run before).IsTotalQueryBound
      (3 * recordBackendCost caps) := by
  cases query with
  | inl chain => exact (record_derive_cost chain primitive before).mono (by unfold recordBackendCost; omega)
  | inr pending =>
    exact record_send_native_cost setup codec reserve caps bytesBound
      (.inr (RawCtxInterpretedSend.nativeSeal (RawCtxChainSend.nativeSeal
        (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending))) primitive before

private theorem receive_execute_queries (kernel : KernelH) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) :
    (RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context).IsTotalQueryBound 52 := by
  have left := RawCtxChainReceiveBounds.receive_bound (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context
  have right : (RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context).IsQueryBoundP
      (fun query => query.isRight = true) 1 := by
    simpa only [RawCtxChainReceive.execute] using
      RawCtxChainReceiveBounds.program_open_bound (Plaintext := RawCtxWholeOwner.Decrypted)
        (RawCtxChainReceive.normalBegin kernel target context)
  apply split_query_cost (fun query => query.isLeft = true) _ 51 1 left
  exact IsQueryBoundP.of_imp (fun query notLeft => by cases query <;> simp_all) right

private theorem send_execute_queries (kernel : KernelH) (context : RawCtxSourceSend.SealContext) :
    (RawCtxChainSend.execute (Output := RawCtxSourceSend.Encrypted) kernel context).IsTotalQueryBound 2 := by
  have left : (RawCtxChainSend.execute (Output := RawCtxSourceSend.Encrypted) kernel context).IsQueryBoundP
      (fun query => query.isLeft = true) 1 := by
    simpa only [RawCtxChainSend.execute] using
      RawCtxChainSend.program_kdf_bound (Output := RawCtxSourceSend.Encrypted) (RawCtxChainSend.normalBegin kernel context)
  have right : (RawCtxChainSend.execute (Output := RawCtxSourceSend.Encrypted) kernel context).IsQueryBoundP
      (fun query => query.isRight = true) 1 := by
    simpa only [RawCtxChainSend.execute] using
      RawCtxChainSend.program_seal_bound (Output := RawCtxSourceSend.Encrypted) (RawCtxChainSend.normalBegin kernel context)
  apply split_query_cost (fun query => query.isLeft = true) _ 1 1 left
  exact IsQueryBoundP.of_imp (fun query notLeft => by cases query <;> simp_all) right

/-- The complete arbitrary-kernel receive uses the original51-derivation/one-opening syntax caps internally. -/
theorem record_receive_program_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (kernel : KernelH) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    (((simulateQ (receiveLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve))
      (RawCtxChainReceive.execute kernel target context)).run primitive).run before).IsTotalQueryBound
      (52 * (3 * recordBackendCost caps)) := by
  exact nested_program_cost (receiveLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve))
    (RawCtxChainReceive.execute kernel target context) 52 (3 * recordBackendCost caps)
    (receive_execute_queries kernel target context)
    (fun query state platform => record_receive_labels_cost setup codec reserve caps bytesBound query state platform) primitive before

/-- The complete source send retains its advanced kernel even after an optional writer refusal. -/
theorem record_send_program_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (kernel : KernelH) (context : RawCtxSourceSend.SealContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × List RawCtxReceive.DecodedFrame) :
    (((simulateQ (sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve))
      (RawCtxChainSend.execute kernel context)).run primitive).run before).IsTotalQueryBound
      (2 * (3 * recordBackendCost caps)) := by
  exact nested_program_cost (sendLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve))
    (RawCtxChainSend.execute kernel context) 2 (3 * recordBackendCost caps)
    (send_execute_queries kernel context)
    (fun query state platform => record_send_labels_cost setup codec reserve caps bytesBound query state platform) primitive before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_native_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_native_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_native_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_native_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_labels_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_labels_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_labels_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_labels_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_program_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_program_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_native_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.nested_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_backend_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_native_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.nested_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_backend_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_labels_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_derive_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_native_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_labels_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_derive_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_native_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_program_cost includes [
  BeaconcryptCore.Computational.RawCtxChainReceiveBounds.receive_bound,
  BeaconcryptCore.Computational.RawCtxChainReceiveBounds.program_open_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_receive_labels_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_program_cost includes [
  BeaconcryptCore.Computational.RawCtxChainSend.program_kdf_bound,
  BeaconcryptCore.Computational.RawCtxChainSend.program_seal_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_send_labels_cost]
