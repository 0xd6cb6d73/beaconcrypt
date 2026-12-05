-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhysicalRouting

/-! Arbitrary adaptive original record programs share one entering physical allowance. Every selected seal is paid by the same reached chain decrease, with full replies, physical/current Native states and known-allocation counter retained. Actual Build/Finish births and the full startup/controller source are separate obligations, not caller certificates. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}

/-- The SAME full adaptive record result retains at most its entering physical allowance. -/
theorem compiled_record_program_allowance
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) A)
    (before : State n source P KemSK) (counter : Nat)
    (result : (A × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((simulateQ (Component.Records.recordQueries reserve route decode) work).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  induction work using OracleComp.inductionOn generalizing before counter result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, reached⟩, next⟩, queried, continued⟩ := supported
    have paid := compiled_record_queries_paid kdf world stop direction ordinal reserve route decode
      query before counter ((reply, reached), next) queried
    have later := ih reply reached next result continued
    change recordQueryCharge direction ordinal query before +
      recordAllowance direction ordinal reached.1.1.server.world.world ≤
        recordAllowance direction ordinal before.1.1.server.world.world at paid
    omega

/-- All adaptive original record operations together spend at most the initial physical allowance, regardless of query count or replies. -/
theorem compiled_record_program_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) A)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((simulateQ (Component.Records.recordQueries reserve route decode) work).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordAllowance direction ordinal before.1.1.server.world.world) := by
  induction work using OracleComp.inductionOn generalizing before counter with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have within := record_query_charge_le direction ordinal query before
    have bounded := compiled_record_queries_bound kdf world stop direction ordinal reserve route decode query before counter
    have composed := isQueryBoundP_bind bounded (m := recordAllowance direction ordinal before.1.1.server.world.world -
      recordQueryCharge direction ordinal query before) (fun actual queried => by
        have paid := compiled_record_queries_paid kdf world stop direction ordinal reserve route decode
          query before counter actual queried
        exact (ih actual.1.1 actual.1.2 actual.2).mono (by omega))
    simpa only [Nat.add_sub_of_le within] using composed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_program_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_program_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_program_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_program_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_paid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_program_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_paid]
