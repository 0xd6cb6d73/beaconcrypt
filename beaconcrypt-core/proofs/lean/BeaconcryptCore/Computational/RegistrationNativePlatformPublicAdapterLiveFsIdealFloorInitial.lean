-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth

/-! Actual initial-seal replies update only original counts, cache and markers. Every concrete query and the complete original first-record client retain the Server peer floor, including arbitrary allocator/writer outcomes and the final reached platform commit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}

private theorem lifted (work : OracleComp ServiceSpec A) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1) (result : A × State n source P KemSK)
    (reached : result ∈ support ((StateT.lift work : ServiceM n source P KemSK A).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨actual, _, same⟩ := reached
  subst result
  exact held

private theorem lifted_query (work : OracleComp ServiceSpec A) (seen : Bool)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (A × Bool) × State n source P KemSK)
    (reached : result ∈ support (((StateT.lift (StateT.lift work : ServiceM n source P KemSK A) :
      StateT Bool (ServiceM n source P KemSK) A).run seen).run before)) : ServerFloorH result.2.1.1 := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨actual, called, same⟩ := reached
  subst result
  obtain ⟨value, _, actualEq⟩ := called
  subst actual
  exact held

/-- The actual final platform rejoin and entered-only seal/write markers keep every stored Server peer. -/
theorem finish_floor (actual : (Initial.Result K × (P × Bool)) × Bool)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1) :
    ServerFloorH (Initial.finishClient actual before).2.1.1 := by
  simp only [Initial.finishClient]
  split <;> split <;> exact held

/-- Every actual seal reply, including component refusal, supplies its own accounting and native floor. -/
theorem account_floor (material : Slot) (context : CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomRecord)) (seen : Bool)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Option CtxRomRecord × Bool) × State n source P KemSK)
    (reached : result ∈ support (((Initial.accountSeal material context work).run seen).run before)) :
    ServerFloorH result.2.1.1 := by
  rw [Initial.account_seal_run, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨reply, called, continued⟩ := reached
  have replyFloor := lifted _ before held reply called
  cases selected : reply.1 with
  | none =>
      simp only [selected, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact replyFloor
  | some record =>
      simp only [selected] at continued
      change result ∈ support (pure ((some record, true), recordKindState .hash false
        (recordKindState .seal false (replaceRecord (afterRecordSeal material context record
          reply.2.1.1.server.world.world) reply.2)))) at continued
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact replyFloor

/-- All literal initial-client query branches preserve the native floor, with both actual seal constructors retained. -/
theorem query_floor (material : Slot) (context : CtxRecordContext) (query : Known.Spec.Domain) (seen : Bool)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Known.Spec.Range query × Bool) × State n source P KemSK)
    (reached : result ∈ support (((Initial.queries material context query).run seen).run before)) :
    ServerFloorH result.2.1.1 := by
  cases query with
  | inl request =>
      cases request with
      | inl request =>
          cases request with
          | inl input => exact lifted_query _ seen before held result reached
          | inr request =>
              cases request with
              | inl input => exact lifted_query _ seen before held result reached
              | inr input => exact account_floor material context _ seen before held result reached
      | inr coin => exact lifted_query _ seen before held result reached
  | inr request =>
      rcases request with ⟨key, decode, request⟩
      cases request with
      | inl request =>
          cases request with
          | inl input => exact lifted_query _ seen before held result reached
          | inr request =>
              cases request with
              | inl input => exact lifted_query _ seen before held result reached
              | inr input => exact account_floor material context _ seen before held result reached
      | inr coin => exact lifted_query _ seen before held result reached

private theorem program_floor (material : Slot) (context : CtxRecordContext) (work : OracleComp Known.Spec A)
    (seen : Bool) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (A × Bool) × State n source P KemSK)
    (reached : result ∈ support (((simulateQ (Initial.queries material context) work).run seen).run before)) :
    ServerFloorH result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing seen before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1.1 middle.1.2 middle.2
        (query_floor material context query seen before held middle called) result continued

/-- The complete original initial-record client retains its actual allocator/writer poststates and supplies every query floor internally. -/
theorem word_floor (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Initial.Result K × State n source P KemSK)
    (reached : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact finish_floor actual.1 actual.2 (program_floor _ _ _ false before held actual called)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.finish_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.finish_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.finish_floor excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.initialSeal]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.account_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.account_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.account_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_seal_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.query_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.query_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.query_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.account_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.word_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.word_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.word_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.finish_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInitial.query_floor]
