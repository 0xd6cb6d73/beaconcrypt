-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownTrace
import BeaconcryptCore.Computational.RegistrationNativeLorRecordSecurity
import BeaconcryptCore.Computational.FullOutputValidationValueGuards

set_option autoImplicit false
set_option warningAsError true

/-! Latest-entry semantics for the accepted archival ghost slot map. The label is recomputed from the final environment's D2 inFlight assignment, not from an old cached slot. A new log entry replaces exactly its handle; concatenation selects the most recent matching entry. These are unconditional list bookkeeping laws and do not assume hidden-view alignment or prove the pending whole-run audit. -/
open CoreModels Aeneas OracleComp OracleSpec
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown (Install Log ghostSlots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open PqxdhDeploymentInterface (Handle)
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

theorem ghost_slots_cons (finalState : EA n mlSource KemSK P) (entry : Install n) (log : Log n) :
    ghostSlots finalState (entry :: log) =
      Function.update (ghostSlots finalState log) entry.handle (slotOf true finalState.entry entry.key) := by
  funext handle
  by_cases same : entry.handle = handle
  · subst handle
    simp [ghostSlots]
  · simp [ghostSlots, same, Ne.symm same]

theorem ghost_slots_append (finalState : EA n mlSource KemSK P) (newer older : Log n) (handle : Handle) :
    ghostSlots finalState (newer ++ older) handle =
      match newer.find? (fun entry => decide (entry.handle = handle)) with
      | some entry => slotOf true finalState.entry entry.key
      | none => ghostSlots finalState older handle := by
  cases found : newer.find? (fun entry => decide (entry.handle = handle)) <;>
    simp [ghostSlots, List.find?_append, found]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_cons

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_cons includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_append

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_append includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots]

/-! Stability of the complete ghost slot map under prefix growth of the entry in-flight list. The local log keys are required to occur in the entering list, so the accepted D2 first-distinct-Message stability theorem applies to each selected entry. These structural conditions must be derived internally for actual runs; this helper does not provide a caller certificate or establish hidden installation alignment, an audit bound or post-free behavior. -/
open CoreModels Aeneas OracleComp OracleSpec
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown (Install Log ghostSlots slotOf_grows)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

theorem ghost_slots_grows (before after : EA n mlSource KemSK P) (log : Log n) (fresh : List Key)
    (grown : after.entry.inFlight = fresh ++ before.entry.inFlight)
    (retained : ∀ entry ∈ log, entry.key ∈ before.entry.inFlight) :
    ghostSlots after log = ghostSlots before log := by
  revert retained
  induction log with
  | nil => intro _; rfl
  | cons entry tail ih =>
    intro retained
    rw [ghost_slots_cons, ghost_slots_cons]
    rw [slotOf_grows before.entry after.entry entry.key fresh grown (retained entry (by simp))]
    rw [ih (fun other member => retained other (by simp [member]))]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_grows

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_grows includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots]

/-! A complete ghost-map update when a new key and its newest log entry are added. Older logged keys retain their D2 slots under prefix growth, and the incoming key keeps the entering slot formula supplied by the accepted first-distinct-Message installation law. The local growth/membership conditions must be derived internally on actual runs; this statement does not assert that a hidden installation succeeded or that its log matches the actual World slots. -/
open CoreModels Aeneas OracleComp OracleSpec
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown (Install Log ghostSlots slotOf_install)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

theorem ghost_slots_cons_install (before after : EA n mlSource KemSK P) (entry : Install n)
    (log : Log n) (fresh : List Key)
    (grown : after.entry.inFlight = fresh ++ entry.key :: before.entry.inFlight)
    (retained : ∀ older ∈ log, older.key ∈ before.entry.inFlight) :
    ghostSlots after (entry :: log) =
      Function.update (ghostSlots before log) entry.handle (slotOf true before.entry entry.key) := by
  rw [ghost_slots_cons,
    ghost_slots_grows before after log (fresh ++ [entry.key])
      (by simpa [List.append_assoc] using grown) retained,
    slotOf_install before.entry after.entry entry.key fresh grown]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_cons_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_cons_install

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_slots_cons_install includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots]

/-! Deterministic observer agreement from the binding A19 test-presence relation. Only the same returned result and admitted-test slot-presence equivalence behind the actual canonical eligibility gate are used. These are local view conditions that the actual until-bad coupling must supply internally; no final caller eligibility, installation, slot or execution certificate is introduced. This theorem does not establish that coupling, its unused-seed audit or its probability bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhDeploymentInterface (Handle Budget Entry)
open RegistrationNativeRecordPackage (View)
open RegistrationNativeLorCanonical (OnTests j w)
open RegistrationNativeLorEntropy (HiddenTests eligibleView winningView)
open RegistrationNativeLorRecordSecurity (recordObserver)
variable {n : Nat} {E Value : Type}

private theorem on_tests_iff (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (transcript : List Entry) (left right : Handle → Prop)
    (related : OnTests crypto wire serverKeyId transcript (fun handle => left handle ↔ right handle)) :
    OnTests crypto wire serverKeyId transcript left ↔ OnTests crypto wire serverKeyId transcript right := by
  constructor
  · intro held before entry after handle a b split query admitted
    exact (related before entry after handle a b split query admitted).mp
      (held before entry after handle a b split query admitted)
  · intro held before entry after handle a b split query admitted
    exact (related before entry after handle a b split query admitted).mpr
      (held before entry after handle a b split query admitted)

theorem record_observer_presence (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) (first second : View n E Value)
    (same : first.result = second.result)
    (presence : ∀ finished, first.result = some finished →
      j crypto wire serverKeyId budget filter target finished.2.1 = true →
        OnTests crypto wire serverKeyId finished.2.1.2.ledger.transcript
          (fun handle => (first.slots handle).isSome ↔ (second.slots handle).isSome)) :
    recordObserver crypto wire serverKeyId budget filter guess target winning first =
      recordObserver crypto wire serverKeyId budget filter guess target winning second := by
  classical
  cases result : first.result with
  | none =>
    have second_result : second.result = none := same.symm.trans result
    simp [recordObserver, eligibleView, winningView, result, second_result]
  | some finished =>
    have second_result : second.result = some finished := same.symm.trans result
    cases eligible : j crypto wire serverKeyId budget filter target finished.2.1 with
    | false =>
      simp [recordObserver, eligibleView, winningView, w, result, second_result, eligible]
    | true =>
      have tests : HiddenTests crypto wire serverKeyId finished first.slots ↔
          HiddenTests crypto wire serverKeyId finished second.slots :=
        and_congr Iff.rfl (on_tests_iff crypto wire serverKeyId finished.2.1.2.ledger.transcript _ _
          (presence finished result eligible))
      simp [recordObserver, eligibleView, winningView, result, second_result, propext tests]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.record_observer_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.record_observer_presence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.record_observer_presence includes [
  BeaconcryptCore.Computational.RegistrationNativeLorRecordSecurity.recordObserver]

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual canonical eligibility on a supported decorated known run implies its original ledger has a cached first test. The actual wrapper supplies its test invariant internally. -/
theorem ghost_eligible_test_cached (target : Fin budget.accept × Fin budget.capacity)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (supported : some finished ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget
      previous ensureInit identityIndex serverKeyId target))
    (filter : RegistrationNativeLorEvents.Filter (Value × Out))
    (eligible : RegistrationNativeLorCanonical.j setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      serverKeyId budget filter target finished.2.1 = true) :
    finished.2.1.2.ledger.test.isSome = true := by
  classical
  obtain ⟨initial, actual⟩ := ghost_ledger configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId target finished supported
  have invariant := RegistrationNativeLedgerTestInvariant.wrap setup.source.crypto
    (RegistrationNativeWire.ledgerCodec
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds _ (finished.2.1.1.1, finished.2.1.2) actual
  have good : RegistrationNativeLorCanonical.GoodAt setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      serverKeyId budget filter target finished.2.1 := of_decide_eq_true eligible
  obtain ⟨session, raw, eligibleAt, _⟩ := good.1
  obtain ⟨handle, tested, _⟩ := eligibleAt.2.1
  change finished.2.1.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first =
    PqxdhRecordLiftIdeal.firstTest finished.2.1.2.ledger.transcript at invariant
  have present := congrArg Option.isSome (invariant.trans tested)
  simpa only [Option.isSome_map, Option.isSome_some] using present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_eligible_test_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_eligible_test_cached

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_eligible_test_cached includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerTestInvariant.wrap,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_ledger]


open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet OnlyWorld restrict)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts (bind_quiet)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (Frontend)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (runFrontend)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P α β : Type}

private theorem restrict_bind (work : OracleComp (Trusted n KemSK) α)
    (next : α → OracleComp (Trusted n KemSK) β)
    (first : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (later : ∀ value, (next value).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (whole : (work >>= next).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (work >>= next) whole = restrict work first >>= fun value => restrict (next value) (later value) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query branch ih =>
    rcases query with query | query
    · change (OracleComp.lift ((EnvEffects n).query query) >>= fun reply =>
        restrict (branch reply >>= next) _) =
        (OracleComp.lift ((EnvEffects n).query query) >>= fun reply => restrict (branch reply) _) >>=
          fun value => restrict (next value) (later value)
      rw [bind_assoc]
      exact bind_congr fun reply => ih reply _ _
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1)

private theorem restrict_congr (left right : OracleComp (Trusted n KemSK) α)
    (first : left.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (second : right.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (same : left = right) :
    restrict left first = restrict right second := by
  subst right
  rfl

theorem run_frontend_bind (slot : Option (Slot n))
    (work : Frontend n KemSK mlSource α) (next : α → Frontend n KemSK mlSource β)
    (first : Quiet work) (later : ∀ value, Quiet (next value)) (before : Tail n mlSource KemSK P) :
    (runFrontend slot (work >>= next) (bind_quiet work next first later)).run before = (do
      let result ← (runFrontend slot work first).run before
      (runFrontend slot (next result.1) (later result.1)).run result.2) := by
  have split : restrict (((work >>= next).run before.beacons).run
      (RegistrationWorldAgreementCompiler.erase before.world)) ((bind_quiet work next first later) _ _) =
      restrict ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world) >>=
        fun result => ((next result.1.1).run result.1.2).run result.2)
        (allQueriesSatisfy_bind (first _ _) (fun result => later result.1.1 result.1.2 result.2)) := by
    apply restrict_congr
    rw [StateT.run_bind, StateT.run_bind]
  unfold runFrontend
  dsimp only [StateT.run] at split ⊢
  have restricted := restrict_bind (work before.beacons (RegistrationWorldAgreementCompiler.erase before.world))
    (fun result => next result.1.1 result.1.2 result.2)
    (first _ _) (fun result => later result.1.1 result.1.2 result.2)
    (allQueriesSatisfy_bind (first _ _) (fun result => later result.1.1 result.1.2 result.2))
  rw [split, restricted]
  simp only [simulateQ_bind, map_bind, bind_map_left]
  rfl

theorem run_frontend_congr (slot : Option (Slot n))
    (left right : Frontend n KemSK mlSource α) (first : Quiet left) (second : Quiet right)
    (same : left = right) (before : Tail n mlSource KemSK P) :
    (runFrontend slot left first).run before = (runFrontend slot right second).run before := by
  subst right
  rfl

theorem run_frontend_pure (slot : Option (Slot n)) (value : α) (before : Tail n mlSource KemSK P) :
    (runFrontend slot (pure value) (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet value)).run before =
      pure (value, before) := by
  rfl

private theorem frontend_return_value (slot : Option (Slot n)) (work : Frontend n KemSK mlSource α)
    (quiet : Quiet work) (value : β) (entry : Tail n mlSource KemSK P) (before : PqxdhRecordLiftProtocol.Control n)
    (result : (β × Tail n mlSource KemSK P) × PqxdhRecordLiftProtocol.Control n)
    (reached : result ∈ support ((simulateQ PqxdhRecordLiftProtocol.effects
      ((runFrontend slot (work >>= fun _ => pure value)
        (bind_quiet _ _ quiet (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet value))).run entry)).run before)) :
    result.1.1 = value := by
  rw [run_frontend_bind slot work (fun _ => pure value) quiet
    (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet value) entry] at reached
  simp only [simulateQ_bind, StateT.run_bind] at reached
  obtain ⟨step, _, tail⟩ := OracleComp.mem_support_bind_peel _ _ reached
  simp only [run_frontend_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at tail
  cases tail
  rfl

variable {ι : Type} {base : OracleSpec ι}
open RegistrationNativeBeaconFrontend (Owner)
open PqxdhServerAuthKeySchedule (Output)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (opening settle descriptor entryAfter)

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem environment_quiet {Value : Type} (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value) :
    (simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) work).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) ih

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
theorem lift_quiet {Value : Type} (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value) :
    Quiet (RegistrationBeaconChargedNative.lift work : Frontend n KemSK mlSource Value) := by
  intro owners environment
  simp only [RegistrationBeaconChargedNative.lift, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
  exact (isQueryBound_map_iff _ _ () _ _).2 (environment_quiet work)

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem read_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    Quiet (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query) :=
  bind_quiet _ _ (updateEnv_quiet _) (fun _ => lift_quiet _)

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
theorem opening_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : Output) :
    Quiet (opening (n := n) (mlSource := mlSource) setup wire agreed output) := by
  have opened : Quiet (simulateQ (RegistrationBeaconChargedSource.primitive
      (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := RegistrationServerRoleBackend.State)
        setup wire)) (RegistrationBeaconSeed.program setup.source agreed output)) := by
    apply simulate_quiet _ _ _ _
    intro query
    rw [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose]
    exact simulate_quiet _ _ (read_quiet setup wire) _
  apply bind_quiet _ _ (updateEnv_quiet _)
  intro first
  dsimp only
  split
  · exact bind_quiet _ _ (updateEnv_quiet _) (fun _ => opened)
  · exact opened

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
theorem settle_quiet (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    Quiet (settle (n := n) (KemSK := KemSK) index owner opened) := by
  cases opened with
  | fail error | div => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
  | ok result =>
    cases result with
    | Err error => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
    | Ok established => exact install_quiet index owner established

private theorem hidden_settle_slot (index : Nat) (owner : Owner mlSource)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (slot : Slot n)
    (entry : Tail n mlSource KemSK P) (before : PqxdhRecordLiftProtocol.Control n)
    (result : (RustM (Option Pqxdh.Bytes) × Tail n mlSource KemSK P) × PqxdhRecordLiftProtocol.Control n)
    (reached : result ∈ support ((simulateQ PqxdhRecordLiftProtocol.effects
      ((runFrontend (some slot) (settle index owner opened) (settle_quiet index owner opened)).run entry)).run before))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    PqxdhRecordLiftIdeal.handleSlot result.2 (.owner owner.worldOwner) = some slot := by
  cases opened with
  | fail error =>
    have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.fail error : RustM (Option Pqxdh.Bytes))
      entry before result reached
    rw [value] at successful
    cases successful
  | div =>
    have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.div : RustM (Option Pqxdh.Bytes))
      entry before result reached
    rw [value] at successful
    cases successful
  | ok opened =>
    cases opened with
    | Err error =>
      have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.ok none : RustM (Option Pqxdh.Bytes))
        entry before result reached
      rw [value] at successful
      cases successful
    | Ok completed => exact hidden_beacon_install_slot index owner completed slot entry before result reached application successful

theorem hidden_beacon_post_slot (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option Output) (slot : Slot n) (entry : Tail n mlSource KemSK P)
    (before : PqxdhRecordLiftProtocol.Control n)
    (result : (RustM (Option Pqxdh.Bytes) × Tail n mlSource KemSK P) × PqxdhRecordLiftProtocol.Control n)
    (reached : result ∈ support ((simulateQ PqxdhRecordLiftProtocol.effects
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (some slot)
        setup wire index owner ready output).run entry)).run before))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    PqxdhRecordLiftIdeal.handleSlot result.2 (.owner owner.worldOwner) = some slot := by
  cases ready with
  | fail error =>
    have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.fail error : RustM (Option Pqxdh.Bytes))
      entry before result reached
    rw [value] at successful
    cases successful
  | div =>
    have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.div : RustM (Option Pqxdh.Bytes))
      entry before result reached
    rw [value] at successful
    cases successful
  | ok ready =>
    cases ready with
    | none =>
      have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.ok none : RustM (Option Pqxdh.Bytes))
        entry before result reached
      rw [value] at successful
      cases successful
    | some ready =>
      cases output with
      | none =>
        have value := frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner) (.ok none : RustM (Option Pqxdh.Bytes))
          entry before result reached
        rw [value] at successful
        cases successful
      | some output =>
        change result ∈ support ((simulateQ PqxdhRecordLiftProtocol.effects
          ((runFrontend (some slot) (opening setup wire (descriptor ready) output >>= settle index owner)
            (bind_quiet _ _ (opening_quiet setup wire (descriptor ready) output) (settle_quiet index owner))).run entry)).run before) at reached
        rw [run_frontend_bind (some slot) _ _ (opening_quiet setup wire (descriptor ready) output)
          (settle_quiet index owner) entry] at reached
        simp only [simulateQ_bind, StateT.run_bind] at reached
        obtain ⟨opened, _, settled⟩ := OracleComp.mem_support_bind_peel _ _ reached
        exact hidden_settle_slot index owner opened.1.1 slot opened.1.2 opened.2 result settled application successful

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_post_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_post_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_post_slot includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installBeacon]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_bind

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_bind excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_congr excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_pure

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_pure excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lift_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lift_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lift_quiet excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_quiet excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.settle_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.settle_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.settle_quiet excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]
