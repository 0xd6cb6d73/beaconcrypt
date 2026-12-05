-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostPoint

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Lift the unchanged Ghost notes through the actual environment lens, classical annotation and native-command lowering. Only the point sampler's auxiliary state is projected away. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The internal source/memo condition ignores the actual note log and is supplied by cold initialization. -/
def GhostPointInvariant (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) : Prop :=
  EntryPointInvariant before.1.entry aux ∧ FlightRefs before.1.entry

private noncomputable def annotatedGhostResult {A : Type} (before : EA n mlSource KemSK P × Log n)
    (result : A × (State n mlSource KemSK P × Log n)) : A × (EA n mlSource KemSK P × Log n) :=
  (result.1,
    ({before.1 with
      entry := result.2.1
      archive := before.1.archive ++ fields before.1.created (native zeroRoots before.1.entry) ++
        (fields before.1.created (native zeroRoots result.2.1) ++ ephemeral (native zeroRoots result.2.1))}, result.2.2))

private theorem ghost_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem ghost_pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem ghost_get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl

private theorem ghost_modify_apply {S : Type} {m : Type → Type} [Monad m] (change : S → S) (before : S) :
    (modify change : StateT S m Unit) before = pure ((), change before) := rfl

private theorem ghost_state_map {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := by
  change (work before >>= fun result => pure (observe result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

section Environment
variable {E I : Type} {base : OracleSpec I}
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

/-- The original before/after annotation over the log-extended source state. The note log is the actual returned log of the original indexed callback. -/
noncomputable def ghostPointAnnotated : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
    (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n))) := fun query before =>
  annotatedGhostResult before <$> (ghostPointTemplate setup checks representation before.1.created selected prepared.pairs
    prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept
    (.inl (before.1.entry.parsedAccepts, query))).run (before.1.entry, before.2)

local notation "pointA" => ghostPointAnnotated setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "actualA" => ghostAnnotatedWith setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden)
  selectedAccept selected prepared

private theorem original_ghost_annotation_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) :
    (actualA query).run before = annotatedGhostResult before <$>
      (ghostTemplateWith setup checks representation before.1.created selected prepared.pairs prepared.publicKey prepared.challenge
        writer credential view failure allocation reserveRegistration reservePeer erased helper
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept
        (.inl (before.1.entry.parsedAccepts, query))).run (before.1.entry, before.2) := by
  simp only [ghostAnnotatedWith, ghostServiceAWith, StateT.run, ghost_bind_apply, ghost_pure_apply,
    map_eq_bind_pure_comp, ghostZoom, bind_assoc, ghost_get_apply, ghost_modify_apply,
    Function.comp_apply, pure_bind]
  rfl

/-- Uniform interpretation restores the complete original annotated Ghost callback, retaining the actual log and every captured field. -/
theorem ghost_point_annotation_source (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) :
    simulateQ entryPointUniform ((pointA query).run before) = (actualA query).run before := by
  rw [original_ghost_annotation_run]
  simp only [ghostPointAnnotated, StateT.run, simulateQ_map]
  have same := ghost_point_template_source setup checks representation before.1.created selected prepared.pairs prepared.publicKey
    prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept
    (.inl (before.1.entry.parsedAccepts, query)) (before.1.entry, before.2)
  exact congrArg (fun distribution => annotatedGhostResult before <$> distribution) same

/-- Every lazy sampler output has the SAME annotated source/log projection and internally maintained memo/live-token facts. -/
theorem ghost_point_annotation_lazy (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before.1.entry aux) (live : FlightRefs before.1.entry) :
    (Prod.map id Prod.fst <$> (entryPointRunHandler pointA query).run (before, aux) = (actualA query).run before) ∧
    ∀ result ∈ support ((entryPointRunHandler pointA query).run (before, aux)),
      EntryPointInvariant result.2.1.1.entry result.2.2 ∧ FlightRefs result.2.1.1.entry := by
  have raw := ghost_point_raw_lazy setup checks representation before.1.created selected prepared.pairs prepared.publicKey
    prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept before.1.entry.parsedAccepts
    query (before.1.entry, before.2) aux holds live
  constructor
  · rw [point_run_projection, original_ghost_annotation_run]
    simp only [ghostPointAnnotated, StateT.run, simulateQ_map, ghost_state_map, Functor.map_map]
    have projected := raw.1
    rw [point_run_projection] at projected
    simp only [StateT.run] at projected
    rw [← projected]
    simp only [Functor.map_map, Prod.map_def, id_eq]
    rfl
  · intro result reached
    change result ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryPointLazy ((pointA query).run before)).run aux) at reached
    simp only [ghostPointAnnotated, StateT.run, simulateQ_map, ghost_state_map, Functor.map_map, support_map] at reached
    obtain ⟨point, supported, same⟩ := reached
    cases same
    apply raw.2 (point.1.1, (point.1.2, point.2))
    change (point.1.1, (point.1.2, point.2)) ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryPointLazy ((ghostPointTemplate setup checks representation before.1.created selected prepared.pairs
        prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept
        (.inl (before.1.entry.parsedAccepts, query))).run (before.1.entry, before.2))).run aux)
    rw [support_map]
    exact ⟨point, supported, rfl⟩

private theorem annotation_program_lazy {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointA) work).run (before, aux) =
      (simulateQ actualA work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointA) work).run (before, aux)),
      GhostPointInvariant result.2.1 result.2.2 := by
  have preserves : ∀ query (current : (EA n mlSource KemSK P × Log n) × EntryPointAux n), GhostPointInvariant current.1 current.2 →
      ∀ result ∈ support ((entryPointRunHandler pointA query).run current), GhostPointInvariant result.2.1 result.2.2 := by
    intro query current prior result reached
    exact (ghost_point_annotation_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (entryPointRunHandler pointA) actualA
      (fun state => GhostPointInvariant state.1 state.2) Prod.fst preserves
      (fun query current prior => (ghost_point_annotation_lazy setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).1)
      work (before, aux) held
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryPointRunHandler pointA)
      (fun state => GhostPointInvariant state.1 state.2) preserves work (before, aux) held

/-- The exact original native-command lowering over the log-retaining named-miss annotation. -/
noncomputable def ghostPointStep : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
    (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n))) := fun command =>
  simulateQ pointA (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))

local notation "pointS" => ghostPointStep setup checks representation writer credential view failure allocation reserveRegistration reservePeer
  erased helper hidden selectedAccept selected prepared
local notation "actualS" => ghostStepWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer
  erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept selected prepared

/-- Uniform interpretation restores every adaptive original environment program with its complete original Ghost log. -/
theorem ghost_point_environment_source {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) :
    simulateQ entryPointUniform ((simulateQ pointS work).run before) = (simulateQ actualS work).run before := by
  apply simulateQ_StateT_compose pointS entryPointUniform actualS
  intro command current
  exact simulateQ_StateT_compose pointA entryPointUniform actualA
    (ghost_point_annotation_source setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) current

private theorem step_point_lazy (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (entryPointRunHandler pointS command).run (before, aux) = (actualS command).run before) ∧
    ∀ result ∈ support ((entryPointRunHandler pointS command).run (before, aux)), GhostPointInvariant result.2.1 result.2.2 := by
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
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) before aux held

/-- The complete adaptive environment has its literal original result and reached EA/log after dropping only sampler auxiliary state. -/
theorem ghost_point_environment_lazy {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointS) work).run (before, aux) =
      (simulateQ actualS work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointS) work).run (before, aux)),
      GhostPointInvariant result.2.1 result.2.2 := by
  have preserves : ∀ command (current : (EA n mlSource KemSK P × Log n) × EntryPointAux n), GhostPointInvariant current.1 current.2 →
      ∀ result ∈ support ((entryPointRunHandler pointS command).run current), GhostPointInvariant result.2.1 result.2.2 := by
    intro command current prior result reached
    exact (step_point_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared command current.1 current.2 prior).2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (entryPointRunHandler pointS) actualS
      (fun state => GhostPointInvariant state.1 state.2) Prod.fst preserves
      (fun command current prior => (step_point_lazy setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared command current.1 current.2 prior).1)
      work (before, aux) held
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryPointRunHandler pointS)
      (fun state => GhostPointInvariant state.1 state.2) preserves work (before, aux) held

/-- The same log-retaining environment beside the full actual World oracle. Only its original named-miss summand is new. -/
noncomputable def ghostPointWorldStep : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
    (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryWorldPointSpec n))) :=
  fun command => entryPointLiftWorld (pointS command)

local notation "pointWS" => ghostPointWorldStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared

/-- The World embedding preserves the complete original annotated Ghost program under uniform interpretation. -/
theorem ghost_point_world_environment_source {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) :
    simulateQ entryWorldUniform ((simulateQ pointWS work).run before) =
      simulateQ PqxdhRecordLiftInterface.effectLift ((simulateQ actualS work).run before) := by
  have lift := simulateQ_StateT_compose pointS entryPointWorld pointWS (fun _ _ => rfl) work before
  rw [← lift, entry_point_world_source, ghost_point_environment_source]

private theorem world_environment_run {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) :
    (simulateQ (entryWorldRunHandler pointWS) work).run (before, aux) =
      simulateQ PqxdhRecordLiftInterface.effectLift ((simulateQ (entryPointRunHandler pointS) work).run (before, aux)) :=
  (simulateQ_StateT_compose (entryPointRunHandler pointS) PqxdhRecordLiftInterface.effectLift
    (entryWorldRunHandler pointWS)
    (fun command current => (entry_point_world_handler pointS command current.1 current.2).symm) work (before, aux)).symm

/-- The complete World-level environment keeps the literal original Ghost result and every log/source field, projecting only private sampler state. -/
theorem ghost_point_world_environment_lazy {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryWorldRunHandler pointWS) work).run (before, aux) =
      simulateQ PqxdhRecordLiftInterface.effectLift ((simulateQ actualS work).run before)) ∧
    ∀ result ∈ support ((simulateQ (entryWorldRunHandler pointWS) work).run (before, aux)),
      GhostPointInvariant result.2.1 result.2.2 := by
  have original := ghost_point_environment_lazy setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared work before aux held
  constructor
  · rw [world_environment_run, ← simulateQ_map, original.1]
  · intro result reached
    rw [world_environment_run] at reached
    exact original.2 result (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate
      PqxdhRecordLiftInterface.effectLift _ reached)

/-- Actual cold initialization supplies the source conditions; the original first/post environment needs no caller capacity, phase or memo certificate. -/
theorem ghost_point_initialized_environment_lazy {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointS) work).run
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []),
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅)) =
      (simulateQ actualS work).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, [])) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointS) work).run
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []),
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅))),
      GhostPointInvariant result.2.1 result.2.2 :=
  ghost_point_environment_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
    hidden selectedAccept selected prepared work
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, [])
    (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) (entry_point_startup_invariant previous initial)

end Environment
/-- Actual platform reservation retains the SAME Ghost log and source/memo invariant on every return/refusal. -/
theorem ghost_point_reserve_invariant {Failure : Type}
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (amount : Nat)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux)
    (result : core.result.Result Unit Failure × (EA n mlSource KemSK P × Log n))
    (reached : result ∈ support ((ghostReserve reserve amount).run before)) :
    GhostPointInvariant result.2 aux ∧ result.2.2 = before.2 := by
  simp only [ghostReserve, StateT.run, support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  cases same
  exact ⟨entry_point_reserve_invariant reserve amount before.1 aux held.1 held.2 actual called, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostPointInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostPointInvariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostPointInvariant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointAnnotated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointAnnotated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointAnnotated includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointTemplate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_raw_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointStep

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointStep includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile.lower]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_annotation_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_initialized_environment_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_initialized_environment_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_initialized_environment_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointWorldStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointWorldStep

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointWorldStep includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLiftWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_reserve_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_reserve_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_reserve_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_reserve_invariant]
