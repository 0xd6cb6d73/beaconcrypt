-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointFamily

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Named entry misses commute through the actual environment lens, classical annotation and command lowering. The private allocator is carried alongside the original environment; its removal retains every original environment field and effect. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The original environment lens over the point-naming oracle, changing only its actual entry coordinate. -/
def entryPointZoom {A : Type} (work : StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) A) :
    StateT (EA n mlSource KemSK P) (OracleComp (EntryPointSpec n)) A := fun before =>
  (fun result => (result.1, { before with entry := result.2 })) <$> work.run before.entry

private theorem point_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem point_pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

section Environment
open BeaconcryptCore.Refinement
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

/-- The actual before/after classical annotation over named misses; every original environment field and callback result is retained. -/
noncomputable def entryPointAnnotated : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
    (StateT (EA n mlSource KemSK P) (OracleComp (EntryPointSpec n))) := fun query before =>
  (fun result => (result.1, { result.2 with archive := before.archive ++ fields before.created (native zeroRoots before.entry) ++
    (fields before.created (native zeroRoots result.2.entry) ++ ephemeral (native zeroRoots result.2.entry)) })) <$>
      (entryPointZoom (entryPointFamily setup checks representation before.created selected prepared.pairs prepared.publicKey
        prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (before.entry.parsedAccepts, query))) query)).run before

private theorem point_annotation_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P) :
    (entryPointAnnotated setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper hidden selectedAccept selected prepared query).run before =
      (fun result => (result.1, { before with entry := result.2, archive := (before.archive ++
        fields before.created (native zeroRoots before.entry) ++
        (fields before.created (native zeroRoots result.2) ++ ephemeral (native zeroRoots result.2))) })) <$>
        (entryPointFamily setup checks representation before.created selected prepared.pairs prepared.publicKey prepared.challenge writer
          credential view failure allocation reserveRegistration reservePeer erased helper
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (before.entry.parsedAccepts, query))) query).run before.entry := by
  simp only [entryPointAnnotated, entryPointZoom, StateT.run, Functor.map_map]

private theorem original_annotation_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential view
      failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query).run before =
      (fun result => (result.1, { before with entry := result.2, archive := (before.archive ++
        fields before.created (native zeroRoots before.entry) ++
        (fields before.created (native zeroRoots result.2) ++ ephemeral (native zeroRoots result.2))) })) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation before.created selected
          prepared.pairs prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased
          helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (before.entry.parsedAccepts, query))) query).run before.entry := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.serviceA, StateT.run,
    point_bind_apply, point_pure_apply, map_eq_bind_pure_comp,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom, bind_assoc]
  rfl

/-- Uniform interpretation of the named misses gives the original complete annotated environment query, including every captured classical field. -/
theorem entry_point_annotation_source (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P) :
    simulateQ entryPointUniform ((entryPointAnnotated setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential view
        failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query).run before := by
  rw [original_annotation_run]
  simp only [entryPointAnnotated, entryPointZoom, StateT.run, simulateQ_map, Functor.map_map]
  have same := entry_point_family_source setup checks representation before.created selected prepared.pairs prepared.publicKey
    prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
      (.inl (before.entry.parsedAccepts, query))) query before.entry
  simp only [StateT.run] at same
  rw [same]

local notation "pointA" => entryPointAnnotated (n := n) (mlSource := mlSource) (P := P) setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "actualA" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA
  (n := n) (mlSource := mlSource) (P := P) setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  hidden selectedAccept selected prepared

/-- Removing the private lazy sampler preserves the complete original classical annotation and every environment field. The memo/allocator and live-reference invariants hold in each supported result. -/
theorem entry_point_annotation_lazy (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (entryPointRunHandler pointA query).run (before, aux) = (actualA query).run before) ∧
    ∀ result ∈ support ((entryPointRunHandler pointA query).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
  have family := entry_point_family_lazy setup checks representation before.created selected prepared.pairs prepared.publicKey
    prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
      (.inl (before.entry.parsedAccepts, query)))
    (OracleComp.lift (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query)) before.entry aux holds live
  simp only [simulateQ_spec_query] at family
  constructor
  · rw [point_run_projection, original_annotation_run, point_annotation_run]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map]
    have projected := family.1
    rw [point_run_projection] at projected
    rw [← projected]
    simp only [Functor.map_map]
  · intro result reached
    change result ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryPointLazy ((pointA query).run before)).run aux) at reached
    rw [point_annotation_run] at reached
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
    obtain ⟨point, supported, equal⟩ := reached
    cases equal
    apply family.2 (point.1.1, (point.1.2, point.2))
    change (point.1.1, (point.1.2, point.2)) ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryPointLazy ((entryPointFamily setup checks representation before.created selected prepared.pairs prepared.publicKey
        prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (before.entry.parsedAccepts, query))) query).run before.entry)).run aux)
    rw [support_map]
    exact ⟨point, supported, rfl⟩

private theorem annotation_program_lazy {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointA) work).run (before, aux) =
      (simulateQ actualA work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointA) work).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
  have preserves : ∀ query current,
      (EntryPointInvariant current.1.entry current.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs current.1.entry) →
      ∀ result ∈ support ((entryPointRunHandler pointA query).run current),
        EntryPointInvariant result.2.1.entry result.2.2 ∧
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
    intro query current prior result reached
    exact (entry_point_annotation_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (entryPointRunHandler pointA) actualA
      (fun state => EntryPointInvariant state.1.entry state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry) Prod.fst preserves
      (fun query current prior => (entry_point_annotation_lazy setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).1)
      work (before, aux) ⟨holds, live⟩
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryPointRunHandler pointA)
      (fun state => EntryPointInvariant state.1.entry state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry) preserves work (before, aux) ⟨holds, live⟩

/-- The original environment command lowering over the named-miss annotation, preserving all malformed and oversized-command behavior. -/
noncomputable def entryPointStep : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
    (StateT (EA n mlSource KemSK P) (OracleComp (EntryPointSpec n))) := fun command =>
  simulateQ pointA (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))

local notation "pointS" => entryPointStep (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  hidden selectedAccept selected prepared
local notation "actualS" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA
  (n := n) (mlSource := mlSource) (P := P) setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared

/-- Naming actual misses and interpreting them uniformly gives the complete original adaptive environment program, with its exact output and full state. -/
theorem entry_point_environment_source {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P) :
    simulateQ entryPointUniform ((simulateQ pointS work).run before) = (simulateQ actualS work).run before := by
  apply simulateQ_StateT_compose pointS entryPointUniform actualS
  intro command current
  exact simulateQ_StateT_compose pointA entryPointUniform actualA
    (entry_point_annotation_source setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) current

private theorem step_point_lazy (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (entryPointRunHandler pointS command).run (before, aux) = (actualS command).run before) ∧
    ∀ result ∈ support ((entryPointRunHandler pointS command).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
  have same : (entryPointRunHandler pointS command).run (before, aux) =
      (simulateQ (entryPointRunHandler pointA)
        (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))).run (before, aux) := by
    change (fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryPointLazy ((simulateQ pointA
        (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))).run before)).run aux = _
    exact (entry_point_run_nested pointA
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) before aux).symm
  rw [same]
  exact annotation_program_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
    erased helper hidden selectedAccept selected prepared
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) before aux holds live

/-- The complete original adaptive environment retains its full output and all semantic state after private sampler projection. Every reached state retains the internally maintained memo/allocator and live-reference facts. -/
theorem entry_point_environment_lazy {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointS) work).run (before, aux) =
      (simulateQ actualS work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointS) work).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
  have preserves : ∀ query current,
      (EntryPointInvariant current.1.entry current.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs current.1.entry) →
      ∀ result ∈ support ((entryPointRunHandler pointS query).run current),
        EntryPointInvariant result.2.1.entry result.2.2 ∧
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
    intro query current prior result reached
    exact (step_point_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (entryPointRunHandler pointS) actualS
      (fun state => EntryPointInvariant state.1.entry state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry) Prod.fst preserves
      (fun query current prior => (step_point_lazy setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).1)
      work (before, aux) ⟨holds, live⟩
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryPointRunHandler pointS)
      (fun state => EntryPointInvariant state.1.entry state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry) preserves work (before, aux) ⟨holds, live⟩

omit primitive in
/-- The actual cold startup environment supplies the memo/allocator and live-token invariants internally, for every supplied original initialization record. -/
theorem entry_point_startup_invariant (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    EntryPointInvariant (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry
      (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) ∧
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry := by
  constructor
  · exact entry_point_invariant_initial
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry
  · intro ready present
    cases present

/-- The complete original environment from its actual cold initialization needs no caller memo, capacity, phase or live-reference certificate. Only private sampler bookkeeping is removed from the full result. -/
theorem entry_point_initialized_environment_lazy {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointS) work).run
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial,
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅)) =
      (simulateQ actualS work).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial)) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointS) work).run
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial,
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅))),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry :=
  entry_point_environment_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
    helper hidden selectedAccept selected prepared work
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial)
    (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅)
    (entry_point_startup_invariant previous initial).1 (entry_point_startup_invariant previous initial).2

end Environment

/-- The actual platform reservation retains the memo/allocator and live-token facts through every original callback result and reached platform state. -/
theorem entry_point_reserve_invariant {Failure : Type}
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (amount : Nat)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry)
    (result : core.result.Result Unit Failure × EA n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserve amount).run before)) :
    EntryPointInvariant result.2.entry aux ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.entry := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA_run, support_map] at reached
  obtain ⟨platform, _, equal⟩ := reached
  cases equal
  refine ⟨entry_point_invariant_frame before.entry _ aux holds rfl rfl, ?_⟩
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refs before.entry _
    ⟨rfl, fun _ present => present⟩ live

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointZoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointZoom

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointZoom excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAnnotated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAnnotated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAnnotated includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFamily, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointZoom]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointStep

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointStep includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAnnotated]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_annotation_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_initial]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_initialized_environment_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_initialized_environment_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_initialized_environment_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_lazy, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_reserve_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_reserve_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_reserve_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_frame]
