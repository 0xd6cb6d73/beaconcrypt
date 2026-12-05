-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditAssignedFamily

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The assigned seed graph is internal to the unchanged archive annotation and native-command lowering. The actual returned log, archive and full source state are retained; World embedding is a forward support projection. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects WorldSpec effectLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The assigned graph, memo/allocator condition and live-reference coverage of the actual decorated environment. Its log is not constrained or reconstructed. -/
def AssignedEA (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) : Prop :=
  AssignedMemo seeds before.1.entry allocator ∧ FlightRefs before.1.entry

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
    (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
local notation "pointA" => ghostPointAnnotated setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "pointS" => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "pointWS" => ghostPointWorldStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared

omit seeds table in
private theorem assigned_annotation_run
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs pointA query).run (before, allocator) =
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
/-- Original before/after archive annotation retains the assigned graph at its actual reached Entry state and allocator. Both original native renderings and the returned log remain present. -/
theorem ghost_annotation_assigned
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((entryFixedHandler outputs pointA query).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 := by
  rw [assigned_annotation_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ghost_template_assigned outputs seeds table setup checks representation before.1.created selected
    prepared.pairs prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer
    erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept
    (.inl (before.1.entry.parsedAccepts, query)) before.1.entry before.2 allocator prior.1 prior.2 actual called

/-- Arbitrary adaptive work over the actual annotated callback preserves the internally supplied graph and live-reference coverage. -/
theorem ghost_annotation_program_assigned {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((simulateQ (entryFixedHandler outputs pointA) work).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (entryFixedHandler outputs pointA)
    (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_annotation_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
      query current.1 current.2 held result called) work (before, allocator) prior result reached

/-- The complete original lowering of each native command preserves the assigned seed graph, including every annotation in the lower AST. -/
theorem ghost_step_assigned (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((entryFixedHandler outputs pointS command).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 := by
  change result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => simulateQ pointA
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))) ()).run (before, allocator)) at reached
  have nested := entry_fixed_nested outputs pointA
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) before allocator
  change (simulateQ (entryFixedHandler outputs pointA)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))).run (before, allocator) =
    (entryFixedHandler outputs (fun (_ : Unit) => simulateQ pointA
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))) ()).run (before, allocator) at nested
  rw [← nested] at reached
  exact ghost_annotation_program_assigned outputs seeds table setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared _ before allocator prior result reached

/-- Every adaptive sequence of original environment commands retains the graph on the same supported reached source state. -/
theorem ghost_environment_assigned {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((simulateQ (entryFixedHandler outputs pointS) work).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (entryFixedHandler outputs pointS)
    (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_step_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
      query current.1 current.2 held result called) work (before, allocator) prior result reached

/-- The exact World embedding changes no source or allocator coordinate. Its supported results retain the assigned graph by forward support transport. -/
theorem ghost_world_step_assigned (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((entryWorldFixedHandler outputs pointWS command).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 := by
  change result ∈ support ((entryWorldFixedHandler outputs (fun query => entryPointLiftWorld (pointS query)) command).run
    (before, allocator)) at reached
  rw [entry_fixed_world_handler] at reached
  exact ghost_step_assigned outputs seeds table setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared command before allocator prior result
    (count_support_simulate effectLift _ reached)

/-- Arbitrary adaptive World-level environment work retains its actual graph, source state and allocator. No World state or accounting field is replaced by a rendering. -/
theorem ghost_world_environment_assigned {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((simulateQ (entryWorldFixedHandler outputs pointWS) work).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (entryWorldFixedHandler outputs pointWS)
    (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_world_step_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
      query current.1 current.2 held result called) work (before, allocator) prior result reached

end Environment

/-- The actual cold source initialization supplies the assigned graph for every seed table; it is vacuous before any receipt and requires no caller certificate. -/
theorem assigned_initial (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    AssignedEA seeds (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, [])
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc := by
  have held := entry_point_startup_invariant previous initial
  refine ⟨⟨⟨held.1.1, held.1.2.1, held.1.2.2.1⟩, ?_⟩, held.2⟩
  intro reference received
  exact False.elim (List.not_mem_nil received)

/-- Actual platform reservation changes only the platform frame and retains the actual log and assigned seed graph on all returns. -/
theorem ghost_reserve_assigned {Failure : Type}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (amount : Nat)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result : core.result.Result Unit Failure × (EA n mlSource KemSK P × Log n))
    (reached : result ∈ support ((ghostReserve reserve amount).run before)) :
    AssignedEA seeds result.2 allocator ∧ result.2.2 = before.2 := by
  simp only [ghostReserve, RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA,
    StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  obtain ⟨reserved, _, rfl⟩ := called
  constructor
  · rcases prior with ⟨⟨fixed, graph⟩, live⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at fixed ⊢
      exact fixed
    · exact graph
    · exact live
  · rfl

private noncomputable def assignedWorldRun {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A) :
    StateT (S × RegistrationNativeG3FirstTouch.Alloc n) (OracleComp (WorldSpec n)) A :=
  entryWorldFixedHandler outputs (fun (_ : Unit) => work) ()

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem assigned_run_bind {S A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A)
    (next : A → StateT S (OracleComp (EntryWorldPointSpec n)) B)
    (before : S × RegistrationNativeG3FirstTouch.Alloc n) :
    (assignedWorldRun outputs (work >>= next)).run before =
      (assignedWorldRun outputs work >>= fun reply => assignedWorldRun outputs (next reply)).run before := by
  simp only [assignedWorldRun, entryWorldFixedHandler, StateT.run, bind_apply, simulateQ_bind,
    map_bind, bind_map_left]

private theorem assigned_forward_run {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (WorldSpec n)) A) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (assignedWorldRun outputs (entryWorldLift work)).run (before, allocator) =
      (fun result => (result.1, (result.2, allocator))) <$> work.run before := by
  have actual := congrArg (fun distribution : OracleComp (WorldSpec n) ((A × S) × RegistrationNativeG3FirstTouch.Alloc n) =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$> distribution)
    (entry_world_original_fixed outputs (work.run before) allocator)
  simpa only [assignedWorldRun, entryWorldFixedHandler, entryWorldLift, StateT.run, Functor.map_map] using actual

private theorem assigned_forward_support {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (WorldSpec n)) A) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (result : A × (S × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((assignedWorldRun outputs (entryWorldLift work)).run (before, allocator))) :
    ∃ actual ∈ support (work.run before), result = (actual.1, (actual.2, allocator)) := by
  rw [assigned_forward_run, support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  exact ⟨actual, called, same.symm⟩

private theorem literal_assigned {A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : OracleComp (WorldSpec n) A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((assignedWorldRun outputs (entryWorldLift (StateT.lift work))).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 := by
  rw [assigned_forward_run, StateT.run_lift, bind_pure_comp] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact prior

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

private theorem point_native_assigned (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n))))
    (environment : ∀ query before allocator, AssignedEA seeds before allocator → ∀ result ∈ support
      ((assignedWorldRun outputs (entryPointLiftWorld (point query))).run (before, allocator)), AssignedEA seeds result.2.1 result.2.2)
    (query : RegistrationNativeInterface.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((assignedWorldRun outputs (pointNative env point query)).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 := by
  rcases query with coin | command
  · exact literal_assigned outputs seeds _ before allocator prior result reached
  · cases command
    case create edPin mlPin keyId => exact environment ⟨.create edPin mlPin keyId, trivial⟩ before allocator prior result reached
    case bundle owner => exact environment ⟨.bundle owner, trivial⟩ before allocator prior result reached
    case accept raw => exact environment ⟨.accept raw, trivial⟩ before allocator prior result reached
    case build session payload => exact environment ⟨.build session payload, trivial⟩ before allocator prior result reached
    case finish owner raw => exact environment ⟨.finish owner raw, trivial⟩ before allocator prior result reached
    case hmac key message => exact environment ⟨.hmac key message, trivial⟩ before allocator prior result reached
    all_goals exact literal_assigned outputs seeds _ before allocator prior result reached

private theorem native_gate_assigned {A Failure : Type}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (size : A → Nat) (output : Option A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result : Option A × (EA n mlSource KemSK P × Log n))
    (reached : result ∈ support ((RegistrationNativePlatformOrdinaryGate.gate (ghostReserve reserve) size output).run before)) :
    AssignedEA seeds result.2 allocator := by
  cases output with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact prior
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨reserved, called, tail⟩ := reached
    have kept := (ghost_reserve_assigned seeds reserve (size value) before allocator prior reserved called).1
    rcases reserved with ⟨reservation, middle⟩
    cases reservation <;> simp only [StateT.run_pure, mem_support_pure_iff] at tail
    all_goals
      cases tail
      exact kept

private theorem native_post_assigned {Failure : Type}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) (ghostReserve reserve) query reply).run before)) :
    AssignedEA seeds result.2 allocator := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact prior
  · cases command
    case serverSend keyId plaintext =>
      exact native_gate_assigned seeds reserve _ reply before allocator prior result
        (count_support_simulate PqxdhRecordLiftInterface.coinLift _ reached)
    case beaconSend owner plaintext =>
      exact native_gate_assigned seeds reserve _ reply before allocator prior result
        (count_support_simulate PqxdhRecordLiftInterface.coinLift _ reached)
    all_goals
      simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, mem_support_pure_iff] at reached
      cases reached
      exact prior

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
    (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
local notation "actualEnv" => ghostEnvWith (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept selected prepared
local notation "pointEnv" => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "pointN" => ghostPointNative setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
include table

/-- The actual native dispatcher and its original post-send gates preserve the internal assigned graph at every supported reply, including successful reservations that still reject the send. -/
theorem ghost_native_assigned (query : RegistrationNativeInterface.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((entryWorldFixedHandler outputs pointN query).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 := by
  change result ∈ support ((assignedWorldRun outputs (do
    let reply ← pointNative actualEnv pointEnv query
    entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query reply))).run
      (before, allocator)) at reached
  rw [assigned_run_bind, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, supported, tail⟩ := reached
  have kept := point_native_assigned outputs seeds actualEnv pointEnv
    (fun command current allocated held result called => ghost_world_step_assigned outputs seeds table setup checks representation
      writer credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
      command current allocated held result called) query before allocator prior middle supported
  obtain ⟨actual, original, same⟩ := assigned_forward_support outputs
    (RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query middle.1)
    middle.2.1 middle.2.2 result tail
  cases same
  exact native_post_assigned seeds reserveFrame query middle.1 middle.2.1 middle.2.2 kept actual original

/-- Every adaptive original native program, including the complete ledger wrapper, retains the assigned graph on its same actual reached source state. -/
theorem ghost_native_program_assigned {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (before : EA n mlSource KemSK P × Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedEA seeds before allocator) (result)
    (reached : result ∈ support ((simulateQ (entryWorldFixedHandler outputs pointN) work).run (before, allocator))) :
    AssignedEA seeds result.2.1 result.2.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (entryWorldFixedHandler outputs pointN)
    (fun state => AssignedEA seeds state.1 state.2)
    (fun query current held result called => ghost_native_assigned outputs seeds table setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
      reserveFrame query current.1 current.2 held result called) work (before, allocator) prior result reached

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AssignedEA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AssignedEA

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AssignedEA excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_program_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_program_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_program_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_step_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_step_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_step_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_annotation_program_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_environment_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_environment_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_environment_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_step_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_step_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_step_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_step_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_environment_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_environment_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_environment_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_step_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_initial

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_initial includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_reserve_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_reserve_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_reserve_assigned excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_world_step_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_program_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_program_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_program_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_native_assigned]
