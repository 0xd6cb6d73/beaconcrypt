-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostFixedEnvironment

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Native dispatch and original post-send reservation gates preserve the actual decorated material relation. Every World reply and platform refusal remains in its original branch. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec coinLift effectLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

private noncomputable def fixedRun {S A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A) :
    StateT ((S × RegistrationNativeG3FirstTouch.Alloc n) × World) ProbComp A :=
  entryWorldFixedProbHandler world outputs (fun (_ : Unit) => work) ()

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem fixed_run_bind {S A B : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A)
    (next : A → StateT S (OracleComp (EntryWorldPointSpec n)) B)
    (before : (S × RegistrationNativeG3FirstTouch.Alloc n) × World) :
    (fixedRun world outputs (work >>= next)).run before =
      ((fixedRun world outputs work) >>= fun reply => fixedRun world outputs (next reply)).run before := by
  simp only [fixedRun, entryWorldFixedProbHandler, entryWorldFixedHandler, StateT.run, bind_apply,
    simulateQ_bind, simulateQ_map, state_map_apply, Functor.map_map, map_bind, bind_map_left]
  rfl

private theorem fixed_run_pure {S A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (value : A) (before : (S × RegistrationNativeG3FirstTouch.Alloc n) × World) :
    (fixedRun world outputs (pure value)).run before = pure (value, before) := by
  simp only [fixedRun, entryWorldFixedProbHandler, entryWorldFixedHandler, StateT.run, pure_apply,
    simulateQ_pure, map_pure]

private theorem fixed_forward_run {S A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (WorldSpec n)) A) (before : S)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    (fixedRun world outputs (entryWorldLift work)).run ((before, alloc), physical) =
      (fun result => (result.1.1, ((result.1.2, alloc), result.2))) <$>
        (simulateQ world (work.run before)).run physical := by
  have source := entry_world_original_fixed outputs (work.run before) alloc
  have actual := congrArg (fun distribution : OracleComp (WorldSpec n) ((A × S) × RegistrationNativeG3FirstTouch.Alloc n) =>
    (fun result : (A × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
      (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ world ((fun result : (A × S) × RegistrationNativeG3FirstTouch.Alloc n =>
        (result.1.1, (result.1.2, result.2))) <$> distribution)).run physical) source
  simpa only [fixedRun, entryWorldFixedProbHandler, entryWorldFixedHandler, entryWorldLift, StateT.run,
    simulateQ_map, state_map_apply, Functor.map_map, Prod.map_def, id_eq] using actual

/-- The complete original World-point controller can be interpreted before or after combining the fixed service and actual World. The entire result/local state/allocator/World is retained. -/
theorem entry_world_fixed_program_nested {I S A : Type} {spec : OracleSpec I}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n))))
    (work : OracleComp spec A) (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    (simulateQ (entryWorldFixedProbHandler world outputs impl) work).run ((before, alloc), physical) =
      (entryWorldFixedProbHandler world outputs (fun (_ : Unit) => simulateQ impl work) ()).run ((before, alloc), physical) := by
  have actual := congrArg (fun distribution =>
      (fun result : (A × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
        (result.1.1, (result.1.2, result.2))) <$> distribution)
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      world (entryWorldFixedHandler outputs impl) work (before, alloc) physical)
  simp only [Functor.map_map] at actual
  change (simulateQ (entryWorldFixedProbHandler world outputs impl) work).run ((before, alloc), physical) = _
  calc
    _ = (fun result : (A × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
          (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ world ((simulateQ (entryWorldFixedHandler outputs impl) work).run (before, alloc))).run physical := by
      have handler : entryWorldFixedProbHandler world outputs impl =
          (world.mapStateTBase (entryWorldFixedHandler outputs impl)).flattenStateT := by
        funext query current
        rfl
      rw [handler]
      simpa only [Function.comp_def, id_map'] using actual.symm
    _ = _ := by
      rw [entry_world_fixed_nested]
      simp only [entryWorldFixedProbHandler, entryWorldFixedHandler, StateT.run, simulateQ_map,
        state_map_apply, Functor.map_map]
private theorem related_world (first second : GhostEAFixedState n mlSource KemSK P World)
    (related : GhostEAFixedRelated first second) (reached : World) :
    GhostEAFixedRelated (first.1, reached) (second.1, reached) := by
  rcases related with ⟨⟨⟨memo, allocated, firstInv, secondInv, firstLive, secondLive, _⟩, logs⟩, frame⟩
  exact ⟨⟨⟨memo, allocated, firstInv, secondInv, firstLive, secondLive, rfl⟩, logs⟩, frame⟩

private theorem literal_relation {A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n) (work : OracleComp (WorldSpec n) A)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((fixedRun world firstTable (entryWorldLift (StateT.lift work))).run first)
      ((fixedRun world secondTable (entryWorldLift (StateT.lift work))).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  have shared : physical = other := related.1.1.2.2.2.2.2.2
  subst other
  rw [fixed_forward_run, fixed_forward_run]
  simp only [StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, related_world _ _ related result.2⟩

private theorem fixed_invariant_frame (before after : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (holds : EntryFixedInvariant before alloc)
    (entries : after.entries = before.entries) (flight : after.inFlight = before.inFlight) :
    EntryFixedInvariant after alloc := by
  unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at *
  simpa only [entries, flight] using holds

private def setPlatform (before : EA n mlSource KemSK P × Log n) (platform : P) : EA n mlSource KemSK P × Log n :=
  ({before.1 with entry := {before.1.entry with platform := platform}}, before.2)

private theorem platform_related
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second)
    (platform : P) (physical : World) :
    GhostEAFixedRelated ((setPlatform first.1.1 platform, first.1.2), physical)
      ((setPlatform second.1.1 platform, second.1.2), physical) := by
  rcases related with ⟨⟨⟨memo, allocated, firstInv, secondInv, firstLive, secondLive, _⟩, logs⟩, frame⟩
  have changed : EntryMemoRelation {first.1.1.1.entry with platform := platform} {second.1.1.1.entry with platform := platform} := by
    refine ⟨⟨?_, memo.1.2⟩, memo.2⟩
    exact congrArg (fun state => {state with platform := platform}) memo.1.1
  refine ⟨⟨⟨changed, allocated,
    fixed_invariant_frame _ _ _ firstInv rfl rfl,
    fixed_invariant_frame _ _ _ secondInv rfl rfl, firstLive, secondLive, rfl⟩, logs⟩, ?_⟩
  exact congrArg (fun state => {state with entry := {state.entry with platform := platform}}) frame


private theorem closed_lift_bind {S A B : Type}
    (work : StateT S ProbComp A) (next : A → StateT S ProbComp B) :
    entryWorldLift (RegistrationNativePlatformGatedRecordInterface.closed (n := n) (work >>= next)) =
      (entryWorldLift (RegistrationNativePlatformGatedRecordInterface.closed work) >>= fun reply =>
        entryWorldLift (RegistrationNativePlatformGatedRecordInterface.closed (next reply))) := by
  funext before
  simp only [entryWorldLift, RegistrationNativePlatformGatedRecordInterface.closed, StateT.run,
    bind_apply, simulateQ_bind]

private theorem closed_lift_pure {S A : Type} (value : A) :
    entryWorldLift (RegistrationNativePlatformGatedRecordInterface.closed (n := n) (pure value : StateT S ProbComp A)) = pure value := by
  funext before
  simp only [entryWorldLift, RegistrationNativePlatformGatedRecordInterface.closed, StateT.run,
    pure_apply, simulateQ_pure]

private theorem reserve_relation {Failure : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (amount : Nat)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((fixedRun world firstTable (entryWorldLift
        (RegistrationNativePlatformGatedRecordInterface.closed (ghostReserve reserve amount)))).run first)
      ((fixedRun world secondTable (entryWorldLift
        (RegistrationNativePlatformGatedRecordInterface.closed (ghostReserve reserve amount)))).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  have shared : physical = other := related.1.1.2.2.2.2.2.2
  subst other
  have platforms : first.1.entry.platform = second.1.entry.platform :=
    congrArg (fun state => state.entry.platform) related.2
  rw [fixed_forward_run, fixed_forward_run]
  simp only [RegistrationNativePlatformGatedRecordInterface.closed, ghostReserve,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA, StateT.run,
    simulateQ_map, state_map_apply, Functor.map_map, Prod.map_def, id_eq, ← platforms]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, platform_related _ _ related result.1.2 result.2⟩

private theorem gate_relation {Failure A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (size : A → Nat) (output : Option A)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((fixedRun world firstTable (entryWorldLift (RegistrationNativePlatformGatedRecordInterface.closed
        (RegistrationNativePlatformOrdinaryGate.gate (ghostReserve reserve) size output)))).run first)
      ((fixedRun world secondTable (entryWorldLift (RegistrationNativePlatformGatedRecordInterface.closed
        (RegistrationNativePlatformOrdinaryGate.gate (ghostReserve reserve) size output)))).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  cases output with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, closed_lift_pure, fixed_run_pure]
    exact relTriple_pure_pure ⟨rfl, related⟩
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, closed_lift_bind, fixed_run_bind, StateT.run_bind]
    apply relTriple_bind (reserve_relation world firstTable secondTable reserve (size value) first second related)
    intro left right pair
    rcases left with ⟨reply, reached⟩
    rcases right with ⟨other, after⟩
    rcases pair with ⟨same, states⟩
    change reply = other at same
    subst other
    cases reply <;> simp only [closed_lift_pure, fixed_run_pure]
    all_goals exact relTriple_pure_pure ⟨rfl, states⟩


private theorem world_lift_pure {S A : Type} (value : A) :
    entryWorldLift (pure value : StateT S (OracleComp (WorldSpec n)) A) = pure value := by
  funext before
  simp only [entryWorldLift, StateT.run, pure_apply, simulateQ_pure]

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

private theorem point_native_relation
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n))))
    (environment : ∀ query first second, GhostEAFixedRelated first second →
      RelTriple
        ((fixedRun world firstTable (entryPointLiftWorld (point query))).run first)
        ((fixedRun world secondTable (entryPointLiftWorld (point query))).run second)
        (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2))
    (query : RegistrationNativeInterface.Spec.Domain)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((fixedRun world firstTable (pointNative env point query)).run first)
      ((fixedRun world secondTable (pointNative env point query)).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  rcases query with coin | command
  · exact literal_relation world firstTable secondTable _ first second related
  · cases command
    case create edPin mlPin keyId => exact environment _ first second related
    case bundle owner => exact environment _ first second related
    case accept raw => exact environment _ first second related
    case build session payload => exact environment _ first second related
    case finish owner raw => exact environment _ first second related
    case hmac key message => exact environment _ first second related
    all_goals exact literal_relation world firstTable secondTable _ first second related

private theorem post_relation {Failure : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((fixedRun world firstTable (entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserve) query reply))).run first)
      ((fixedRun world secondTable (entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserve) query reply))).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformGatedNativeEntropy.post, world_lift_pure, fixed_run_pure]
    exact relTriple_pure_pure ⟨rfl, related⟩
  · cases command
    case serverSend keyId plaintext => exact gate_relation world firstTable secondTable reserve _ reply first second related
    case beaconSend owner plaintext => exact gate_relation world firstTable secondTable reserve _ reply first second related
    all_goals
      simp only [RegistrationNativePlatformGatedNativeEntropy.post, world_lift_pure, fixed_run_pure]
      exact relTriple_pure_pure ⟨rfl, related⟩

section Native
variable {E I Failure : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
local notation "actualEnv" => ghostEnvWith (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) selectedAccept selected prepared
local notation "pointEnv" => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper true selectedAccept selected prepared
local notation "pointN" => ghostPointNative setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper reserveFrame true selectedAccept selected prepared
include materials

/-- The actual complete native dispatcher and its original post-send reservation gates preserve the actual EA/log, memo/fallback and full reached World for material-equal fixed tables. -/
theorem ghost_fixed_native_relation (query : RegistrationNativeInterface.Spec.Domain)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((entryWorldFixedProbHandler world firstTable pointN query).run first)
      ((entryWorldFixedProbHandler world secondTable pointN query).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  change RelTriple
    ((fixedRun world firstTable (do
      let reply ← pointNative actualEnv pointEnv query
      entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query reply))).run first)
    ((fixedRun world secondTable (do
      let reply ← pointNative actualEnv pointEnv query
      entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query reply))).run second) _
  rw [fixed_run_bind, fixed_run_bind, StateT.run_bind, StateT.run_bind]
  apply relTriple_bind (point_native_relation world firstTable secondTable actualEnv pointEnv
    (fun command first second related => ghost_fixed_world_step_relation firstTable secondTable materials setup checks representation
      writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared world
      command first second related) query first second related)
  intro left right pair
  rcases left with ⟨reply, reached⟩
  rcases right with ⟨other, after⟩
  rcases pair with ⟨same, states⟩
  change reply = other at same
  subst other
  exact post_relation world firstTable secondTable reserveFrame query reply reached after states

omit primitive materials in
private theorem native_controller_run {J A : Type} {spec : OracleSpec J}
    (left right : QueryImpl spec (StateT (GhostEAFixedState n mlSource KemSK P World) ProbComp))
    (step : ∀ query first second, GhostEAFixedRelated first second →
      RelTriple ((left query).run first) ((right query).run second)
        (fun a b => a.1 = b.1 ∧ GhostEAFixedRelated a.2 b.2))
    (work : OracleComp spec A) (first second : GhostEAFixedState n mlSource KemSK P World)
    (related : GhostEAFixedRelated first second) :
    RelTriple ((simulateQ left work).run first) ((simulateQ right work).run second)
      (fun a b => a.1 = b.1 ∧ GhostEAFixedRelated a.2 b.2) := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => exact relTriple_pure_pure ⟨rfl, related⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    apply relTriple_bind (step query first second related)
    intro a b pair
    rcases a with ⟨answer, after⟩
    rcases b with ⟨other, reached⟩
    rcases pair with ⟨same, states⟩
    change answer = other at same
    subst other
    exact ih answer after reached states

/-- Every adaptive original native program, including the complete ledger wrapper, retains the actual decorated material relation and literal reached World. -/
theorem ghost_fixed_native_program {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((simulateQ (entryWorldFixedProbHandler world firstTable pointN) work).run first)
      ((simulateQ (entryWorldFixedProbHandler world secondTable pointN) work).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) :=
  native_controller_run _ _
    (ghost_fixed_native_relation world firstTable secondTable materials setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper reserveFrame selectedAccept selected prepared) work first second related

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_program_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_program_nested

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_program_nested includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_fixed_nested]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_step_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_relation]
