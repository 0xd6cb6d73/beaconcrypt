-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditAssignedSource

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The exact known source comparison is retained through the original archive annotation, command lowering and World embedding. The assigned graph is supplied internally by the same supported fixed-table execution. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects WorldSpec effectLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeG3GuardedMaterializedWorld (realize)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private noncomputable def annotatedEA (before : EA n mlSource KemSK P) (after : State n mlSource KemSK P) :
    EA n mlSource KemSK P :=
  {before with
    entry := after
    archive := before.archive ++ fields before.created (native zeroRoots before.entry) ++
      (fields before.created (native zeroRoots after) ++ ephemeral (native zeroRoots after))}

private noncomputable def assignedAnnotatedResult {A : Type} (before : EA n mlSource KemSK P × Log n)
    (result : A × ((State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n)) :
    A × ((EA n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n) :=
  (result.1, ((annotatedEA before.1 result.2.1.1, result.2.1.2), result.2.2))

private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem effects_seed_swap (seeds : Slot n → PqxdhRecordLiftSeed.Seed) :
    realize seeds ∘ₛ effectLift = effectLift ∘ₛ seedEffects seeds := by
  funext query
  rcases query with coin | capability
  · rfl
  · cases capability <;> try rfl
    case installServer keyId binding reference => cases reference <;> rfl
    case installBeacon owner shell reference => cases reference <;> rfl

private theorem fixed_world_source_seed {J S : Type} {spec : OracleSpec J}
    (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (query : spec.Domain) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (source : simulateQ (seedEffects seeds) ((entryFixedHandler outputs left query).run (before, allocator)) =
      (entryFixedHandler outputs right query).run (before, allocator)) :
    simulateQ (realize seeds)
      ((entryWorldFixedHandler outputs (fun query => entryPointLiftWorld (left query)) query).run (before, allocator)) =
      (entryWorldFixedHandler outputs (fun query => entryPointLiftWorld (right query)) query).run (before, allocator) := by
  rw [entry_fixed_world_handler, entry_fixed_world_handler, ← QueryImpl.simulateQ_compose,
    effects_seed_swap, QueryImpl.simulateQ_compose, source]

private theorem world_program_seed {J S A : Type} {spec : OracleSpec J}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : QueryImpl spec (StateT S (OracleComp (WorldSpec n)))) (Inv : S → Prop)
    (keeps : ∀ query before, Inv before → ∀ result ∈ support ((left query).run before), Inv result.2)
    (step : ∀ query before, Inv before → simulateQ (realize seeds) ((left query).run before) = (right query).run before)
    (work : OracleComp spec A) (before : S) (prior : Inv before) :
    simulateQ (realize seeds) ((simulateQ left work).run before) = (simulateQ right work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure reply => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [step query before prior]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro ⟨reply, current⟩ supported
    have original : (reply, current) ∈ support ((left query).run before) := by
      apply count_support_simulate (realize seeds)
      rw [step query before prior]
      exact supported
    exact ih reply current (keeps query before prior (reply, current) original)

section Environment
variable {E I : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
local notation "pointA" hidden => ghostPointAnnotated setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "pointS" hidden => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "pointWS" hidden => ghostPointWorldStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared

omit seeds table in
private theorem annotation_run (hidden : Bool)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (pointA hidden) query).run (before, allocator) =
      assignedAnnotatedResult before <$>
        (entryFixedHandler outputs
          (ghostPointTemplate setup checks representation before.1.created selected prepared.pairs prepared.publicKey prepared.challenge
            writer credential view failure allocation reserveRegistration reservePeer erased helper
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept)
          (.inl (before.1.entry.parsedAccepts, query))).run ((before.1.entry, before.2), allocator) := by
  simp only [entryFixedHandler, ghostPointAnnotated, StateT.run, simulateQ_map,
    state_map_apply, Functor.map_map, assignedAnnotatedResult, annotatedEA]
  rfl

include table
/-- Original before/after archive annotation retains the exact known source after seed materialization. The original source result and actual returned log are unchanged. -/
theorem annotation_source_seed
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (pointA true) query).run (before, allocator)) =
      (entryFixedHandler outputs (pointA false) query).run (before, allocator) := by
  rw [annotation_run, annotation_run, simulateQ_map]
  rw [ghost_template_source_seed outputs seeds table setup checks representation before.1.created selected
    prepared.pairs prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer
    erased helper selectedAccept (.inl (before.1.entry.parsedAccepts, query)) before.1.entry before.2 allocator prior.1 prior.2]

/-- Arbitrary adaptive work over the actual annotated callback has the exact known fixed source under the same internally preserved graph. -/
theorem annotation_program_source_seed {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (seedEffects seeds) ((simulateQ (entryFixedHandler outputs (pointA true)) work).run (before, allocator)) =
      (simulateQ (entryFixedHandler outputs (pointA false)) work).run (before, allocator) :=
  source_program_seed seeds _ _ (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_annotation_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper true selectedAccept selected prepared
      query current.1 current.2 held result called)
    (fun query current held => annotation_source_seed outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      query current.1 current.2 held) work (before, allocator) prior

/-- The complete original native-command lowering restores the known fixed source, preserving every annotation and original lower query. -/
theorem step_source_seed (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs (pointS true) command).run (before, allocator)) =
      (entryFixedHandler outputs (pointS false) command).run (before, allocator) := by
  have actual := annotation_program_source_seed outputs seeds table setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) before allocator prior
  rw [entry_fixed_nested, entry_fixed_nested] at actual
  exact actual

/-- Every adaptive sequence of original environment commands has the exact known fixed source under materialization. -/
theorem environment_source_seed {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (seedEffects seeds) ((simulateQ (entryFixedHandler outputs (pointS true)) work).run (before, allocator)) =
      (simulateQ (entryFixedHandler outputs (pointS false)) work).run (before, allocator) :=
  source_program_seed seeds _ _ (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_step_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper true selectedAccept selected prepared
      query current.1 current.2 held result called)
    (fun query current held => step_source_seed outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      query current.1 current.2 held) work (before, allocator) prior

/-- World-level seed materialization is the exact original Env seed interpretation at an embedded callback, without a World rendering or accounting mask. -/
theorem world_step_source_seed (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (realize seeds) ((entryWorldFixedHandler outputs (pointWS true) command).run (before, allocator)) =
      (entryWorldFixedHandler outputs (pointWS false) command).run (before, allocator) :=
  fixed_world_source_seed outputs seeds (pointS true) (pointS false) command before allocator
    (step_source_seed outputs seeds table setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared command before allocator prior)

/-- The complete original World environment has the known source after materialization, with its full local state and allocator retained. -/
theorem world_environment_source_seed {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (realize seeds) ((simulateQ (entryWorldFixedHandler outputs (pointWS true)) work).run (before, allocator)) =
      (simulateQ (entryWorldFixedHandler outputs (pointWS false)) work).run (before, allocator) :=
  world_program_seed seeds _ _ (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_world_step_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper true selectedAccept selected prepared
      query current.1 current.2 held result called)
    (fun query current held => world_step_source_seed outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      query current.1 current.2 held) work (before, allocator) prior

end Environment
private noncomputable def fixedRun {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A) :
    StateT (S × RegistrationNativeG3FirstTouch.Alloc n) (OracleComp (WorldSpec n)) A :=
  entryWorldFixedHandler outputs (fun (_ : Unit) => work) ()

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem fixed_run_bind {S A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A)
    (next : A → StateT S (OracleComp (EntryWorldPointSpec n)) B)
    (before : S × RegistrationNativeG3FirstTouch.Alloc n) :
    (fixedRun outputs (work >>= next)).run before =
      (fixedRun outputs work >>= fun reply => fixedRun outputs (next reply)).run before := by
  simp only [fixedRun, entryWorldFixedHandler, StateT.run, bind_apply, simulateQ_bind,
    map_bind, bind_map_left]

private theorem world_forward_run {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (WorldSpec n)) A) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (fixedRun outputs (entryWorldLift work)).run (before, allocator) =
      (fun result => (result.1, (result.2, allocator))) <$> work.run before := by
  have actual := congrArg (fun distribution : OracleComp (WorldSpec n) ((A × S) × RegistrationNativeG3FirstTouch.Alloc n) =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$> distribution)
    (entry_world_original_fixed outputs (work.run before) allocator)
  simpa only [fixedRun, entryWorldFixedHandler, entryWorldLift, StateT.run, Functor.map_map] using actual

private theorem world_forward_seed {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : StateT S (OracleComp (WorldSpec n)) A) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (source : simulateQ (realize seeds) (left.run before) = right.run before) :
    simulateQ (realize seeds) ((fixedRun outputs (entryWorldLift left)).run (before, allocator)) =
      (fixedRun outputs (entryWorldLift right)).run (before, allocator) := by
  rw [world_forward_run, world_forward_run, simulateQ_map, source]

private theorem world_coin_seed {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : ProbComp A) :
    simulateQ (realize seeds) (simulateQ PqxdhRecordLiftInterface.coinLift work) = simulateQ PqxdhRecordLiftInterface.coinLift work := by
  rw [← QueryImpl.simulateQ_compose]
  have neutral : realize seeds ∘ₛ PqxdhRecordLiftInterface.coinLift = PqxdhRecordLiftInterface.coinLift := by
    funext coin
    rfl
  rw [neutral]

private noncomputable def pointNative (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n)))) :
    QueryImpl RegistrationNativeInterface.Spec (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryWorldPointSpec n)))
  | .inr (.create edPin mlPin keyId) => entryPointLiftWorld (point ⟨.create edPin mlPin keyId, trivial⟩)
  | .inr (.bundle owner) => entryPointLiftWorld (point ⟨.bundle owner, trivial⟩)
  | .inr (.accept raw) => entryPointLiftWorld (point ⟨.accept raw, trivial⟩)
  | .inr (.build session payload) => entryPointLiftWorld (point ⟨.build session payload, trivial⟩)
  | .inr (.finish owner raw) => entryPointLiftWorld (point ⟨.finish owner raw, trivial⟩)
  | .inr (.hmac key message) => entryPointLiftWorld (point ⟨.hmac key message, trivial⟩)
  | query => entryWorldLift (RegistrationNativeEntropyWorld.native env query)

private theorem point_native_source_seed (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (leftEnv rightEnv : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (left right : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n))))
    (environment : ∀ query before allocator, AssignedEA seeds before allocator →
      simulateQ (realize seeds) ((fixedRun outputs (entryPointLiftWorld (left query))).run (before, allocator)) =
        (fixedRun outputs (entryPointLiftWorld (right query))).run (before, allocator))
    (query : RegistrationNativeInterface.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (realize seeds) ((fixedRun outputs (pointNative leftEnv left query)).run (before, allocator)) =
      (fixedRun outputs (pointNative rightEnv right query)).run (before, allocator) := by
  rcases query with coin | command
  · apply world_forward_seed
    simp only [RegistrationNativeEntropyWorld.native, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, realize,
      PqxdhRecordLiftInterface.coinLift, simulateQ_pure]
  · cases command
    case create edPin mlPin keyId => exact environment ⟨.create edPin mlPin keyId, trivial⟩ before allocator prior
    case bundle owner => exact environment ⟨.bundle owner, trivial⟩ before allocator prior
    case accept raw => exact environment ⟨.accept raw, trivial⟩ before allocator prior
    case build session payload => exact environment ⟨.build session payload, trivial⟩ before allocator prior
    case finish owner raw => exact environment ⟨.finish owner raw, trivial⟩ before allocator prior
    case hmac key message => exact environment ⟨.hmac key message, trivial⟩ before allocator prior
    all_goals
      apply world_forward_seed
      simp only [RegistrationNativeEntropyWorld.native, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, realize,
        PqxdhRecordLiftInterface.effectLift, simulateQ_pure]

private theorem post_source_seed {Failure : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (before : EA n mlSource KemSK P × Log n) :
    simulateQ (realize seeds)
      ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) (ghostReserve reserve) query reply).run before) =
      (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserve) query reply).run before := by
  rcases query with coin | command
  · rfl
  · cases command
    case serverSend keyId plaintext => exact world_coin_seed seeds _
    case beaconSend owner plaintext => exact world_coin_seed seeds _
    all_goals rfl

section Native
variable {Failure : Type}
variable {E I : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
local notation "actualEnv" hidden => ghostEnvWith (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept selected prepared
local notation "pointS" hidden => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "pointN" hidden => ghostPointNative setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
include table

/-- The actual native dispatcher and original post-send reservation gates have the known fixed source after materialization, with complete source state and allocator retained. -/
theorem native_source_seed (query : RegistrationNativeInterface.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (realize seeds) ((entryWorldFixedHandler outputs (pointN true) query).run (before, allocator)) =
      (entryWorldFixedHandler outputs (pointN false) query).run (before, allocator) := by
  change simulateQ (realize seeds) ((fixedRun outputs (do
    let reply ← pointNative (actualEnv true) (pointS true) query
    entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query reply))).run (before, allocator)) =
    (fixedRun outputs (do
      let reply ← pointNative (actualEnv false) (pointS false) query
      entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query reply))).run (before, allocator)
  rw [fixed_run_bind, fixed_run_bind, StateT.run_bind, StateT.run_bind, simulateQ_bind]
  rw [point_native_source_seed outputs seeds (actualEnv true) (actualEnv false) (pointS true) (pointS false)
    (fun command current allocated held => world_step_source_seed outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared command current allocated held)
    query before allocator prior]
  apply bind_congr
  rintro ⟨reply, current, allocated⟩
  exact world_forward_seed outputs seeds _ _ current allocated (post_source_seed seeds reserveFrame query reply current)

/-- Every adaptive original native program, including the complete first-phase ledger wrapper, has the known fixed source under the same internally supplied graph. -/
theorem native_program_source_seed {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) :
    simulateQ (realize seeds) ((simulateQ (entryWorldFixedHandler outputs (pointN true)) work).run (before, allocator)) =
      (simulateQ (entryWorldFixedHandler outputs (pointN false)) work).run (before, allocator) :=
  world_program_seed seeds _ _ (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_native_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper true selectedAccept selected prepared reserveFrame
      query current.1 current.2 held result called)
    (fun query current held => native_source_seed outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame
      query current.1 current.2 held) work (before, allocator) prior

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_program_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_program_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_program_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_program_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_program_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.environment_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.environment_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.environment_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_step_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_step_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_step_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_environment_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_environment_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_environment_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_step_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_step_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_program_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_program_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_program_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_source_seed]
