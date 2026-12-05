-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial

/-! Successful original initial-record replies carry the same pending kernel through the writer, allocation branches and complete interpreted client. Forward support reasoning retains arbitrary callback poststates and asserts no poststate equality or caller lineage certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response response)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}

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

private theorem simulate_subset {J I B : Type} {spec : OracleSpec J} {base : OracleSpec I}
    (implementation : QueryImpl spec (OracleComp base)) (work : OracleComp spec B)
    (result : B) (reached : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure, support_pure] using reached
  | query_bind query suffix ih =>
      rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at reached
      obtain ⟨reply, _, continued⟩ := reached
      exact (mem_support_bind_iff _ _ _).mpr ⟨reply, by simp, ih reply continued⟩

private theorem nested_result (material : Slot) (context : CtxRecordContext) (work : OracleComp Known.Spec A)
    (seen : Bool) (before : State n source P KemSK) (result : (A × Bool) × State n source P KemSK)
    (reached : result ∈ support (((simulateQ (Initial.queries material context) work).run seen).run before)) :
    result.1.1 ∈ support work := by
  induction work using OracleComp.inductionOn generalizing seen before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      simp
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, _, continued⟩ := reached
      exact (mem_support_bind_iff _ _ _).mpr ⟨middle.1.1, by simp,
        ih middle.1.1 middle.1.2 middle.2 result continued⟩

/-- The actual original record writer restores exactly the entered opaque kernel on every successful response. -/
theorem record_kernel (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (record : CtxRomRecord)
    (before : P) (result : RustM (core.result.Result (Response K) pqxdh.ServerState) × P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record).run before))
    (responseValue : Response K) (successful : result.1 = ok (.Ok responseValue)) :
    responseValue.kernel = value.kernel := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program, StateT.run_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  obtain ⟨original, _, same⟩ := rust_origin (response value.kernel) actual.1 responseValue successful
  exact (congrArg Response.kernel same).symm

/-- The literal seal/writer boundary keeps that same kernel for every successful supported response. -/
theorem sealing_kernel (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8)
    (before : P) (result : Initial.Result K × P)
    (reached : result ∈ support ((Initial.sealing decode writer value plaintext).run before))
    (responseValue : Response K) (successful : result.1 = some (ok (.Ok responseValue))) :
    responseValue.kernel = value.kernel := by
  simp only [Initial.sealing, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨reply, _, continued⟩ := reached
  cases reply with
  | none =>
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      cases successful
  | some record =>
      change result ∈ support (simulateQ Known.coin ((fun actual => (some actual.1, actual.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record).run before)) at continued
      rw [simulateQ_map, support_map] at continued
      obtain ⟨actual, called, rfl⟩ := continued
      exact record_kernel writer value record before actual (simulate_subset _ _ actual called)
        responseValue (Option.some.inj successful)

/-- Every original plaintext/allocation branch returns the entered kernel on success while retaining actual platform outcomes. -/
theorem client_kernel (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : P) (result : Initial.Result K × P)
    (reached : result ∈ support ((Initial.client decode allocation writer value).run before))
    (responseValue : Response K) (successful : result.1 = some (ok (.Ok responseValue))) :
    responseValue.kernel = value.kernel := by
  cases plaintext : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context with
  | Single bytes =>
      simp only [Initial.client, plaintext] at reached
      exact sealing_kernel decode writer value bytes before result reached responseValue successful
  | Prefixed header application =>
      simp only [Initial.client, Initial.prepare, plaintext, StateT.run, mem_support_bind_iff] at reached
      obtain ⟨allocated, _, continued⟩ := reached
      cases outcome : allocated.1 with
      | fail error =>
          simp only [outcome, support_pure, Set.mem_singleton_iff] at continued
          subst result
          cases successful
      | div =>
          simp only [outcome, support_pure, Set.mem_singleton_iff] at continued
          subst result
          cases successful
      | ok optional =>
          cases optional with
          | none =>
              simp only [outcome, support_pure, Set.mem_singleton_iff] at continued
              subst result
              cases successful
          | some bytes =>
              simp only [outcome] at continued
              exact sealing_kernel decode writer value bytes allocated.2 result continued responseValue successful

/-- The complete interpreted word client carries the same pending kernel, preserving arbitrary lower callback poststates in its support argument. -/
theorem word_kernel (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (result : Initial.Result K × State n source P KemSK)
    (reached : result ∈ support ((Initial.wordClient decode allocation writer value).run before))
    (responseValue : Response K) (successful : result.1 = some (ok (.Ok responseValue))) :
    responseValue.kernel = value.kernel := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact client_kernel decode (Initial.platformAllocation allocation) (Initial.platformWriter writer) value
    (before.1.1.platform, false) actual.1.1 (nested_result _ _ _ false before actual called) responseValue successful

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.record_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.record_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.record_kernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.initialSeal]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.sealing_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.sealing_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.sealing_kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.record_kernel]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.client_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.client_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.client_kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.sealing_kernel]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.word_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.word_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.word_kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier.client_kernel]
