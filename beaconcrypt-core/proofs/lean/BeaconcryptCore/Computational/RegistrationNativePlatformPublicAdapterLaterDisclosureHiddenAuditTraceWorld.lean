-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwners
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowInv

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Exact original guarded World/derived-slot carrier for the unary native-history invariant. Both the actual World and actual trace remain at the reached state; source support projection drops only instrumentation. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat}

/-- The original query with only its derived true-install trace added. -/
noncomputable def traceWorldLeaf : QueryImpl (WorldSpec n)
    (StateT (Handle → Option (Slot n)) (OracleComp (WorldSpec n))) :=
  fun query => slotTrace (OracleComp.lift ((WorldSpec n).query query))

private theorem trace_leaf_program {A : Type} (work : OracleComp (WorldSpec n) A) :
    simulateQ traceWorldLeaf work = slotTrace work := by
  rfl

/-- Actual guarded World and actual derived trace, with trace first and physical World second. -/
noncomputable def tracedWorld {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) ProbComp) :=
  ((CborRecordWorldSimulation.guarded setup codec route).mapStateTBase traceWorldLeaf).flattenStateT

/-- The joint trace/World handler is exactly the nested original guarded interpretation of the traced original program. -/
theorem traced_world_program_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n) :
    (simulateQ (tracedWorld setup codec route) work).run (slots, before) =
      (fun result : (A × (Handle → Option (Slot n))) × PqxdhRecordLiftWorld.State n =>
        (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route) ((slotTrace work).run slots)).run before := by
  have actual := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (CborRecordWorldSimulation.guarded setup codec route) traceWorldLeaf work slots before
  rw [trace_leaf_program] at actual
  have mapped := congrArg (fun computation =>
    (fun result : (A × (Handle → Option (Slot n))) × PqxdhRecordLiftWorld.State n =>
      (result.1.1, (result.1.2, result.2))) <$> computation) actual
  simpa only [tracedWorld, Functor.map_map, Prod.mk.eta, id_map'] using mapped.symm

/-- Every reached joint trace/World result is reached by the same literal nested original computation. -/
theorem traced_world_nested_support {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) work).run (slots, before))) :
    ((result.1, result.2.1), result.2.2) ∈ support
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route) ((slotTrace work).run slots)).run before) := by
  rw [traced_world_program_source, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact called

/-- Dropping only the physical World from an actual reached trace run yields the same full supported original traced return. -/
theorem traced_world_free_support {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) work).run (slots, before))) :
    (result.1, result.2.1) ∈ support ((slotTrace work).run slots) := by
  have nested := traced_world_nested_support setup codec route work slots before result reached
  apply OracleComp.support_simulateQ_run'_subset (CborRecordWorldSimulation.guarded setup codec route) ((slotTrace work).run slots) before
  rw [StateT.run'_eq, support_map]
  exact ⟨((result.1, result.2.1), result.2.2), nested, rfl⟩

/-- The native invariant sees the exact reached source state, exact reached trace and exact reached physical World. No state is selected from a related marginal. -/
theorem traced_native_free_support {ι KemSK Reader Response E Failure : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (entry : E) (slots : Handle → Option (Slot n))
    (before : PqxdhRecordLiftWorld.State n)
    (result : RegistrationNativeInterface.Spec.Range query × (E × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)))
    (reached : result ∈ support ((nativeJoint env reserve (tracedWorld setup codec route) query).run (entry, (slots, before)))) :
    ((result.1, result.2.1), result.2.2.1) ∈ support
      ((slotTrace ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run entry)).run slots) := by
  change result ∈ support ((fun reached => (reached.1.1, (reached.1.2, reached.2))) <$>
    (simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run entry)).run (slots, before)) at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact traced_world_free_support setup codec route _ slots before actual called

/-- Dropping only the trace recovers the literal original complete guarded World run, including its whole client return and physical accounting. -/
theorem traced_world_original_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => (result.1, result.2.2)) <$> (simulateQ (tracedWorld setup codec route) work).run (slots, before) =
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run before := by
  have actual := congrArg (fun computation =>
    (simulateQ (CborRecordWorldSimulation.guarded setup codec route) computation).run before) (slot_trace_erase work slots)
  rw [traced_world_program_source]
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using actual

/-- The actual reached physical World and source reply remain supported after dropping the derived trace. -/
theorem traced_world_original_support {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) work).run (slots, before))) :
    (result.1, result.2.2) ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run before) := by
  rw [← traced_world_original_source setup codec route work slots before, support_map]
  exact ⟨result, reached, rfl⟩

/-- Actual hidden-slot presence persists through every original guarded suffix, retaining the reached World and all refusal paths. -/
theorem traced_world_presence {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n) (handle : Handle)
    (present : (slots handle).isSome = true)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) work).run (slots, before))) :
    (result.2.1 handle).isSome = true := by
  exact slot_trace_persists work slots handle present (result.1, result.2.1)
    (traced_world_free_support setup codec route work slots before result reached)

/-- Restricted Env queries have no CBOR record-refusal branch: their guarded World interpretation is exactly the original physical effects handler. -/
theorem guarded_env_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) A) :
    simulateQ (CborRecordWorldSimulation.guarded setup codec route) (simulateQ effectLift work) =
      simulateQ PqxdhRecordLiftWorld.effects work := by
  rw [← QueryImpl.simulateQ_compose]
  have source : CborRecordWorldSimulation.guarded (n := n) setup codec route ∘ₛ effectLift (n := n) = PqxdhRecordLiftWorld.effects (n := n) := by
    funext query
    simp only [QueryImpl.apply_compose, effectLift, simulateQ_spec_query]
    rfl
  rw [source]

/-- The exact reached Env source result and actual physical World satisfy the original joint-run support, after dropping only the trace. -/
theorem traced_env_physical_support {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) A)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift work)).run (slots, before))) :
    (result.1, result.2.2) ∈ support ((simulateQ PqxdhRecordLiftWorld.effects work).run before) := by
  have direct := traced_world_original_support setup codec route (simulateQ effectLift work) slots before result reached
  rw [guarded_env_source] at direct
  exact direct

/-- The native invariant retains an actual physical-World supported result as well as its reached trace, without replacing either state coordinate. -/
theorem traced_native_physical_support {ι KemSK Reader Response E Failure : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (entry : E) (slots : Handle → Option (Slot n))
    (before : PqxdhRecordLiftWorld.State n)
    (result : RegistrationNativeInterface.Spec.Range query × (E × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)))
    (reached : result ∈ support ((nativeJoint env reserve (tracedWorld setup codec route) query).run (entry, (slots, before)))) :
    ((result.1, result.2.1), result.2.2.2) ∈ support
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run entry)).run before) := by
  change result ∈ support ((fun reached => (reached.1.1, (reached.1.2, reached.2))) <$>
    (simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run entry)).run (slots, before)) at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact traced_world_original_support setup codec route _ slots before actual called

/-- Actual Env callback support retains the exact entry and physical World of the existing joint source interpreter. -/
theorem traced_env_joint_support {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    {mlSource : RegistrationNativeMldsa.Source} {P : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (entry : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : (A × RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ effectLift (work.run entry))).run (slots, before))) :
    (result.1.1, (result.1.2, result.2.2)) ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun work).run (entry, before)) := by
  have actual := traced_env_physical_support setup codec route (work.run entry) slots before result reached
  change (result.1.1, (result.1.2, result.2.2)) ∈ support
    ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ PqxdhRecordLiftWorld.effects (work.run entry)).run before)
  rw [support_map]
  exact ⟨(result.1, result.2.2), actual, rfl⟩

/-- Existing source/physical owner alignment laws transfer to the SAME actual traced Env result; only the derived trace is projected away for their application. -/
theorem traced_env_owner_alignment {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    {mlSource : RegistrationNativeMldsa.Source} {P : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (entry : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (held : ∀ result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun work).run (entry, before)),
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.OwnersAligned result.2.1 result.2.2)
    (result : (A × RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ effectLift (work.run entry))).run (slots, before))) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.OwnersAligned result.1.2 result.2.2 := by
  exact held _ (traced_env_joint_support setup codec route work entry slots before result reached)

/-- The accepted generic frozen-owner frame applies to arbitrary hidden callbacks at the exact reached trace/physical source cut. Its local scope conditions remain internal to actual callback proofs. -/
theorem traced_env_frozen_owner_alignment {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    {mlSource : RegistrationNativeMldsa.Source} {P : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (kept : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Keeps
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.ownerIndices work)
    (entry : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (aligned : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.OwnersAligned entry before)
    (result : (A × RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ effectLift (work.run entry))).run (slots, before))) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.OwnersAligned result.1.2 result.2.2 := by
  apply traced_env_owner_alignment setup codec route work entry slots before _ result reached
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.frame_aligned work kept entry before aligned

/-- Actual guarded record calls keep the physical owner count for ANY original codec. Guard refusal and all Server/Beacon send/raw failures remain in the same computation. -/
theorem guarded_record_owner_length {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((CborRecordWorldSimulation.guarded setup codec route (.inr (.inr query))).run before)) :
    result.2.owners.length = before.owners.length := by
  simp only [CborRecordWorldSimulation.guarded, StateT.run] at reached
  split at reached
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl
  · rcases query with server | ⟨owner, beacon⟩
    · rcases server with request | raw
      · exact congrArg List.length
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverStep_owners setup codec route (.inl request) before result reached)
      · exact congrArg List.length
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverStep_owners setup codec route (.inr raw) before result reached)
    · rcases beacon with plaintext | raw
      · exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconStep_owners setup codec owner (.inl plaintext) before result reached
      · exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconStep_owners setup codec owner (.inr raw) before result reached

/-- Derived trace instrumentation retains the same physical owner count on every actual record query. -/
theorem traced_record_owner_length {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : (WorldSpec n).Range (.inr (.inr query)) × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((tracedWorld setup codec route (.inr (.inr query))).run (slots, before))) :
    result.2.2.owners.length = before.owners.length := by
  have actual := traced_world_original_support setup codec route
    (OracleComp.lift ((WorldSpec n).query (.inr (.inr query)))) slots before result
    (by simpa only [simulateQ_spec_query] using reached)
  simp only [simulateQ_spec_query] at actual
  exact guarded_record_owner_length setup codec route query before (result.1, result.2.2) actual

/-- Frozen Env callbacks retain the exact reached physical owner count under actual guarded trace interpretation. The scope condition is local and discharged by original callback facts. -/
theorem traced_env_owner_length {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) A)
    (frozen : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Frozen)
    (slots : Handle → Option (Slot n)) (before : PqxdhRecordLiftWorld.State n)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift work)).run (slots, before))) :
    result.2.2.owners.length = before.owners.length := by
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.run_length work frozen before
    (result.1, result.2.2) (traced_env_physical_support setup codec route work slots before result reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traceWorldLeaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traceWorldLeaf

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traceWorldLeaf includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slotTrace]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tracedWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tracedWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tracedWorld includes [BeaconcryptCore.Computational.CborRecordWorldSimulation.guarded]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_program_source includes [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_nested_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_nested_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_nested_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_free_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_free_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_free_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_nested_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_native_free_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_native_free_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_native_free_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_free_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_erase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_presence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_presence includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_persists]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_env_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_env_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_env_source includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_physical_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_physical_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_physical_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_env_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_native_physical_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_native_physical_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_native_physical_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_original_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_joint_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_joint_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_joint_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_physical_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_alignment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_alignment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_joint_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_frozen_owner_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_frozen_owner_alignment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_frozen_owner_alignment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.frame_aligned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_record_owner_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_record_owner_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_record_owner_length includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverStep_owners]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_record_owner_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_record_owner_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_record_owner_length includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_record_owner_length]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_length includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.run_length]
