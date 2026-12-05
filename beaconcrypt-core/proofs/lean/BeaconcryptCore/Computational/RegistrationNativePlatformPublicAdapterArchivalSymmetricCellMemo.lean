-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient
/-! Shared source memoization remains consistent through every internal native/platform/cell reply. This supports interleaving arbitrary root/KEM callbacks with the same ongoing cache; no cache reset or independence assumption is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo
open PqxdhJointKdf PqxdhJointKdfGame
open RawCtxKdfRequestTable (Table Consistent)
variable {S J Value : Type} {spec : OracleSpec J}

/-- The original source-cell table stays consistent on every supported internal query, including arbitrary noncell platform poststates and repeated cell hits. -/
theorem query_consistent (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl spec (StateT S ProbComp))
    (query : (spec + JointKdfRO).Domain) (before : S × Table) (ready : Consistent source before.2)
    (result : (spec + JointKdfRO).Range query × (S × Table))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler other
      (RawCtxKdfRequestTable.memoImpl source) query).run before)) : Consistent source result.2.2 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler, StateT.run, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact ready
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler, StateT.run] at supported
    have step : RawCtxKdfRequestTable.memoImpl source request before.2 =
        pure (productionStream source.crypto request, before.2.cacheQuery request (productionStream source.crypto request)) :=
      RawCtxKdfRequestTable.memo_step source before.2 ready request
    rw [step, map_pure, mem_support_pure_iff] at supported
    cases supported
    exact RawCtxKdfRequestTable.consistent_record source before.2 ready request

/-- Any complete adaptive internal tree preserves source-cache consistency without restricting noncell replies or native/platform state. -/
theorem program_consistent (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl spec (StateT S ProbComp))
    (work : OracleComp (spec + JointKdfRO) Value) (before : S × Table) (ready : Consistent source before.2)
    (result : Value × (S × Table))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler other
      (RawCtxKdfRequestTable.memoImpl source)) work).run before)) : Consistent source result.2.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current => Consistent source current.2)
    _ work before ready result supported
  intro query current valid output called
  exact query_consistent source other query current valid output called

open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Ambient)
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient (compile other direct native_source)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error) (erased : commitment.CommitmentTranscript)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- A reached consistent prior cache is retained through the complete actual native/platform continuation, rather than being reset at each source callback. -/
theorem prior_source (work : OracleComp (Ambient n source E) Value)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) (cache : Table)
    (consistent : Consistent setup.source cache) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (before, previous) =
      (fun result => (result.1.1, (result.1.2, result.2.1))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler
          (other allocation reserveRegistration reservePeer reserveFrame helper writer) (RawCtxKdfRequestTable.memoImpl setup.source))
          ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before)).run (previous, cache) := by
  rw [native_source setup checks wire route representation created credential view failure erased allocation
    reserveRegistration reservePeer reserveFrame helper writer work before previous]
  have shared : RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler
      (other allocation reserveRegistration reservePeer reserveFrame helper writer) (RawCtxKdfRequestTable.memoImpl setup.source) =
      RawCtxKdfRequestTable.tableImpl setup.source (other allocation reserveRegistration reservePeer reserveFrame helper writer) := by
    funext query state
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler,
      RawCtxKdfRequestTable.tableImpl, StateT.run, bind_pure_comp]
  rw [shared]
  have complete := RawCtxKdfRequestTable.table_complete setup.source
    (other allocation reserveRegistration reservePeer reserveFrame helper writer)
    ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before) previous cache consistent
  unfold direct
  rw [complete, Functor.map_map]

noncomputable def cached : QueryImpl (Ambient n source E)
    (StateT (RegistrationNativeKemServerState.State n source × (P × Table)) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler
      (other allocation reserveRegistration reservePeer reserveFrame helper writer) (RawCtxKdfRequestTable.memoImpl setup.source))
      ((compile setup checks wire route representation created credential view failure erased query).run before.1)).run before.2

/-- The persistent compiled ambient callback erases only its consistent memo cache, retaining every original native and platform effect. -/
theorem cached_source (query : (Ambient n source E).Domain)
    (before : RegistrationNativeKemServerState.State n source × (P × Table)) (ready : Consistent setup.source before.2.2) :
    (fun result => (result.1, (result.2.1, result.2.2.1))) <$>
      (cached setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
        created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (before.1, before.2.1) := by
  have sourceLaw := prior_source setup checks wire route representation created credential view failure erased allocation
    reserveRegistration reservePeer reserveFrame helper writer ((Ambient n source E).query query : OracleComp (Ambient n source E) ((Ambient n source E).Range query)) before.1 before.2.1 before.2.2 ready
  simpa only [cached, StateT.run, simulateQ_spec_query, Functor.map_map] using sourceLaw.symm

/-- Every actual compiled ambient callback preserves the source-cache certificate on all supported replies, including refusal, failure and dynamic platform poststates. -/
theorem cached_consistent (query : (Ambient n source E).Domain)
    (before : RegistrationNativeKemServerState.State n source × (P × Table)) (ready : Consistent setup.source before.2.2)
    (result : (Ambient n source E).Range query × (RegistrationNativeKemServerState.State n source × (P × Table)))
    (supported : result ∈ support ((cached setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer query).run before)) : Consistent setup.source result.2.2.2 := by
  simp only [cached, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact program_consistent setup.source (other allocation reserveRegistration reservePeer reserveFrame helper writer)
    _ before.2 ready actual called

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.query_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.query_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.program_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.program_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.prior_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.prior_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached_consistent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo
