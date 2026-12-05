-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatTokens

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Issued hidden-install attempts are proof bookkeeping. The physical World marker is related to an earlier same-role attempt, so an internally proved one-attempt bound supplies freshness before the next request. Refusals count as issued attempts and are retained verbatim. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec Role Slot)

/-- The role of an actual hidden installation request; known installations and all ordinary requests are excluded. -/
def hiddenAttempt {n : Nat} : (WorldSpec n).Domain → Option Role
  | .inr (.inl (.inr (.installServer _ _ (.hidden _)))) => some .server
  | .inr (.inl (.inr (.installBeacon _ _ (.hidden _)))) => some .beacon
  | _ => none

/-- Internal counts include every issued hidden request, including requests later refused by the physical administrative gate. -/
abbrev AttemptCounts := Role → Nat

def countAttempt {n : Nat} (query : (WorldSpec n).Domain) (counts : AttemptCounts) : AttemptCounts :=
  fun role => counts role + if hiddenAttempt query = some role then 1 else 0

private theorem count_attempt_mono {n : Nat} (query : (WorldSpec n).Domain) (counts : AttemptCounts) (role : Role) :
    counts role ≤ countAttempt query counts role := by
  unfold countAttempt
  omega

private theorem count_attempt_hit {n : Nat} (query : (WorldSpec n).Domain) (counts : AttemptCounts) (role : Role)
    (hit : hiddenAttempt query = some role) : countAttempt query counts role = counts role + 1 := by
  simp only [countAttempt, hit, ite_true]

/-- A used physical marker has an actual earlier issued request of that role. This is maintained internally from the empty World. -/
def UsedCounts {n : Nat} (world : PqxdhRecordLiftWorld.State n) (counts : AttemptCounts) : Prop :=
  ∀ slot role, world.used slot role = true → 0 < counts role

/-- This stronger local fresh-request condition implies the requested administrative-gate freshness without needing a caller gate or vacancy certificate. -/
def FreshAttempt {n : Nat} (query : (WorldSpec n).Domain) (world : PqxdhRecordLiftWorld.State n) : Prop :=
  ∀ role, hiddenAttempt query = some role → ∀ slot, world.used slot role = false


/-- The locally derived role freshness supplies the requested exact Server slot, without using vacancy as an extra assumption. -/
theorem fresh_attempt_server {n : Nat} (world : PqxdhRecordLiftWorld.State n) (keyId : U64)
    (binding : PqxdhRecordLiftInterface.PeerBinding) (slot : Slot n)
    (fresh : FreshAttempt (.inr (.inl (.inr (.installServer keyId binding (.hidden slot))))) world) :
    world.used slot .server = false := fresh .server rfl slot

/-- The locally derived role freshness supplies the requested exact Beacon slot, including inactive or missing-owner refusal requests. -/
theorem fresh_attempt_beacon {n : Nat} (world : PqxdhRecordLiftWorld.State n) (owner : Nat)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (slot : Slot n)
    (fresh : FreshAttempt (.inr (.inl (.inr (.installBeacon owner shell (.hidden slot))))) world) :
    world.used slot .beacon = false := fresh .beacon rfl slot

/-- State of the proof-only attempt monitor. The original World is kept in full. -/
structure AttemptState (n : Nat) where
  world : PqxdhRecordLiftWorld.State n
  counts : AttemptCounts
  violation : Bool

/-- The monitor runs the unchanged guarded World and only adds the two internal bookkeeping coordinates. -/
noncomputable def attemptWorld {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (WorldSpec n) (StateT (AttemptState n) ProbComp) := by
  classical
  exact fun query before => do
    let result ← (CborRecordWorldSimulation.guarded setup codec route query).run before.world
    pure (result.1, ⟨result.2, countAttempt query before.counts,
      before.violation || !decide (FreshAttempt query before.world)⟩)


/-- Erasing only proof bookkeeping preserves the entire actual guarded World computation. -/
theorem attempts_world_projection {n : Nat} {ι KemSK Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) Value) (before : AttemptState n) :
    Prod.map id AttemptState.world <$> (simulateQ (attemptWorld setup codec route) work).run before =
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run before.world := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (attemptWorld setup codec route) (CborRecordWorldSimulation.guarded setup codec route) AttemptState.world
  intro query current
  simp [attemptWorld, StateT.run, bind_pure_comp, Functor.map_map, Prod.map]

/-- Internally counted attempts never decrease, on every supported original computation and through every refusal path. -/
theorem attempts_count_mono {n : Nat} {ι KemSK Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) Value) (before : AttemptState n) :
    ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before),
      ∀ role, before.counts role ≤ result.2.counts role := by
  refine simulateQ_run_preserves_inv_of_query (attemptWorld setup codec route)
    (fun current => ∀ role, before.counts role ≤ current.counts role) ?_ work before (fun _ => le_rfl)
  intro query current held result reached role
  simp only [attemptWorld, StateT.run, bind_pure_comp, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact (held role).trans (count_attempt_mono query current.counts role)



/-- A query-scope bound derived inside a callback bounds the corresponding proof counter under the actual World. No resource bound is requested from the final client. -/
theorem attempts_count_bound {n : Nat} {ι KemSK Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (role : Role) (work : OracleComp (WorldSpec n) Value) (limit : Nat)
    (bound : work.IsQueryBoundP (fun query => hiddenAttempt query = some role) limit) (before : AttemptState n) :
    ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before),
      result.2.counts role ≤ before.counts role + limit := by
  induction work using OracleComp.inductionOn generalizing before limit with
  | pure value =>
    intro result reached
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at reached
    subst reached
    exact Nat.le_add_right _ _
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    intro result reached
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, called, continued⟩ := reached
    simp only [attemptWorld, StateT.run, bind_pure_comp, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    have after := ih actual.1 _ (bound.2 actual.1) _ result continued
    by_cases hit : hiddenAttempt query = some role
    · have positive : 0 < limit := bound.1.resolve_left (not_not_intro hit)
      simp only [hit, ite_true, countAttempt] at after
      omega
    · simpa only [hit, ite_false, countAttempt, Nat.add_zero] using after

/-- No-install scope is the zero-cost case and preserves the exact issued count. -/
theorem attempts_count_free {n : Nat} {ι KemSK Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (role : Role) (work : OracleComp (WorldSpec n) Value)
    (free : work.IsQueryBoundP (fun query => hiddenAttempt query = some role) 0) (before : AttemptState n)
    (result) (reached : result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before)) :
    result.2.counts role = before.counts role := by
  have upper := attempts_count_bound setup codec route role work 0 free before result reached
  have lower := attempts_count_mono setup codec route work before result reached role
  omega

private theorem resolve_used_frame {n : Nat} (role : Role) (reference : PqxdhRecordLiftInterface.KernelRef n)
    (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.resolve role reference).run before)) : result.2.used = before.used := by
  cases reference with
  | known kernel =>
    simp only [PqxdhRecordLiftWorld.resolve, StateT.run_pure, mem_support_pure_iff] at reached
    subst reached
    rfl
  | hidden slot =>
    obtain ⟨seed, _, _, _, used, _⟩ := PqxdhRecordLiftWorld.resolve_hidden_facts role slot before result reached
    exact used

private theorem install_server_used {n : Nat} (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (reference : PqxdhRecordLiftInterface.KernelRef n) (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.installServer keyId binding reference).run before)) :
    ∀ slot role, result.2.used slot role = true → before.used slot role = true ∨
      hiddenAttempt (.inr (.inl (.inr (.installServer keyId binding reference)))) = some role := by
  cases found : before.server with
  | none =>
    simp only [PqxdhRecordLiftWorld.installServer, StateT.run, found, mem_support_pure_iff] at reached
    subst reached
    exact fun _ _ used => .inl used
  | some server =>
    simp only [PqxdhRecordLiftWorld.installServer, StateT.run, found] at reached
    split_ifs at reached with admitted
    · simp only [bind_pure_comp, support_map] at reached
      obtain ⟨inner, called, rfl⟩ := reached
      have kept := resolve_used_frame .server reference before inner called
      intro slot role used
      cases reference with
      | known kernel => exact .inl (by simpa only [PqxdhRecordLiftWorld.markUsed, kept] using used)
      | hidden index =>
        by_cases same : role = .server
        · subst role
          exact .inr rfl
        · apply Or.inl
          by_cases sameSlot : slot = index
          · subst slot
            simpa [PqxdhRecordLiftWorld.markUsed, Function.update_apply, same, kept] using used
          · simpa [PqxdhRecordLiftWorld.markUsed, Function.update_apply, sameSlot, kept] using used
    · simp only [mem_support_pure_iff] at reached
      subst reached
      exact fun _ _ used => .inl used

private theorem install_beacon_used {n : Nat} (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (reference : PqxdhRecordLiftInterface.KernelRef n) (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.installBeacon owner shell reference).run before)) :
    ∀ slot role, result.2.used slot role = true → before.used slot role = true ∨
      hiddenAttempt (.inr (.inl (.inr (.installBeacon owner shell reference)))) = some role := by
  simp only [PqxdhRecordLiftWorld.installBeacon, StateT.run] at reached
  split_ifs at reached with admitted
  · simp only [bind_pure_comp, support_map] at reached
    obtain ⟨inner, called, rfl⟩ := reached
    have kept := resolve_used_frame .beacon reference before inner called
    intro slot role used
    cases reference with
    | known kernel => exact .inl (by simpa only [PqxdhRecordLiftWorld.markUsed, kept] using used)
    | hidden index =>
      by_cases same : role = .beacon
      · subst role
        exact .inr rfl
      · apply Or.inl
        by_cases sameSlot : slot = index
        · subst slot
          simpa [PqxdhRecordLiftWorld.markUsed, Function.update_apply, same, kept] using used
        · simpa [PqxdhRecordLiftWorld.markUsed, Function.update_apply, sameSlot, kept] using used
  · simp only [mem_support_pure_iff] at reached
    subst reached
    exact fun _ _ used => .inl used

private theorem capability_used {n : Nat} (query : (PqxdhRecordLiftInterface.CapabilitySpec n).Domain)
    (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.capability query).run before)) :
    ∀ slot role, result.2.used slot role = true → before.used slot role = true ∨
      hiddenAttempt (.inr (.inl (.inr query))) = some role := by
  cases query with
  | installServer keyId binding ref => exact install_server_used keyId binding ref before result reached
  | installBeacon owner shell ref => exact install_beacon_used owner shell ref before result reached
  | advanceOwner owner phase =>
    simp only [PqxdhRecordLiftWorld.capability, StateT.run] at reached
    split at reached
    · split_ifs at reached <;> simp only [mem_support_pure_iff] at reached <;>
        subst reached <;> exact fun _ _ used => .inl used
    · simp only [mem_support_pure_iff] at reached
      subst reached
      exact fun _ _ used => .inl used
  | hash bytes =>
    simp only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled, StateT.run,
      bind_pure_comp, Functor.map_map, support_map] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    exact fun _ _ used => .inl used
  | peerPresent keyId | ownerPresent owner | appendOwner sender identity phase =>
    simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_pure_iff] at reached
    subst reached
    exact fun _ _ used => .inl used

private theorem effects_used {n : Nat} (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.effects query).run before)) :
    ∀ slot role, result.2.used slot role = true → before.used slot role = true ∨
      hiddenAttempt (.inr (.inl query)) = some role := by
  cases query with
  | inl coin =>
    simp only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.sampled, StateT.run,
      bind_pure_comp, support_map] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    exact fun _ _ used => .inl used
  | inr request => exact capability_used request (PqxdhRecordLiftWorld.chargeEffect (.inr request) before) result reached

private theorem server_used {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.serverStep setup codec route query).run before)) :
    result.2.used = before.used := by
  cases found : before.server with
  | none =>
    cases query <;>
      simp only [PqxdhRecordLiftWorld.serverStep, StateT.run, found, mem_support_pure_iff] at reached <;>
      subst reached <;> rfl
  | some server =>
    simp only [PqxdhRecordLiftWorld.serverStep, StateT.run, found, bind_pure_comp, support_map] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    rfl

private theorem beacon_used {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.beaconStep setup codec owner query).run before)) :
    result.2.used = before.used := by
  cases found : before.owners[owner]? with
  | none =>
    simp only [PqxdhRecordLiftWorld.beaconStep, StateT.run, found, mem_support_pure_iff] at reached
    subst reached
    rfl
  | some owner =>
    simp only [PqxdhRecordLiftWorld.beaconStep, StateT.run, found, bind_pure_comp, support_map] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    rfl

/-- On every actual guarded World query, a used marker was already present or this exact query issued a hidden installation of the same role. Ordinary operations, known kernels, size refusal and the opposite role do not create it. -/
theorem guarded_used_origin {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain)
    (before : PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((CborRecordWorldSimulation.guarded setup codec route query).run before)) :
    ∀ slot role, result.2.used slot role = true → before.used slot role = true ∨ hiddenAttempt query = some role := by
  change result ∈ support (match CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
    | some reply => pure (reply, before)
    | none => (PqxdhRecordLiftWorld.handler setup codec route query).run before) at reached
  split at reached
  · simp only [mem_support_pure_iff] at reached
    subst reached
    exact fun _ _ used => .inl used
  · cases query with
    | inl created =>
      cases found : before.server <;>
        simp only [PqxdhRecordLiftWorld.handler, PqxdhRecordLiftWorld.initializeServer, StateT.run, found,
          mem_support_pure_iff] at reached <;>
        subst reached <;> exact fun _ _ used => .inl used
    | inr query =>
      cases query with
      | inl effect => exact effects_used effect before result reached
      | inr record =>
        have same : result.2.used = before.used := by
          cases record with
          | inl server =>
            cases server with
            | inl input => exact server_used setup codec route (.inl input) before result reached
            | inr raw => exact server_used setup codec route (.inr raw) before result reached
          | inr beacon =>
            rcases beacon with ⟨owner, request⟩
            cases request with
            | inl input => exact beacon_used setup codec owner (.inl input) before result reached
            | inr raw => exact beacon_used setup codec owner (.inr raw) before result reached
        intro slot role used
        exact .inl (by simpa only [same] using used)

private def AttemptInvariant {n : Nat} (state : AttemptState n) : Prop :=
  UsedCounts state.world state.counts ∧ (state.violation = true → ∃ role, 2 ≤ state.counts role)

private theorem fresh_of_count_zero {n : Nat} (query : (WorldSpec n).Domain) (world : PqxdhRecordLiftWorld.State n)
    (counts : AttemptCounts) (prior : UsedCounts world counts)
    (zero : ∀ role, hiddenAttempt query = some role → counts role = 0) : FreshAttempt query world := by
  intro role hit slot
  cases used : world.used slot role with
  | false => rfl
  | true => have positive := prior slot role used; have empty := zero role hit; omega

private theorem not_fresh_count {n : Nat} (query : (WorldSpec n).Domain) (world : PqxdhRecordLiftWorld.State n)
    (counts : AttemptCounts) (prior : UsedCounts world counts) (failure : ¬FreshAttempt query world) :
    ∃ role, 2 ≤ countAttempt query counts role := by
  classical
  by_contra absent
  apply failure
  apply fresh_of_count_zero query world counts prior
  intro role hit
  have below : countAttempt query counts role < 2 := by
    by_contra no
    exact absent ⟨role, Nat.le_of_not_gt no⟩
  rw [count_attempt_hit query counts role hit] at below
  omega

private theorem attempt_step_invariant {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain)
    (frame : ∀ (world : PqxdhRecordLiftWorld.State n) result,
      result ∈ support ((CborRecordWorldSimulation.guarded setup codec route query).run world) →
        ∀ slot role, result.2.used slot role = true → world.used slot role = true ∨ hiddenAttempt query = some role)
    (before : AttemptState n) (prior : AttemptInvariant before) (result)
    (reached : result ∈ support ((attemptWorld setup codec route query).run before)) : AttemptInvariant result.2 := by
  classical
  simp only [attemptWorld, StateT.run, bind_pure_comp, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  refine ⟨?_, ?_⟩
  · intro slot role used
    change 0 < countAttempt query before.counts role
    rcases frame before.world actual called slot role used with old | new
    · exact lt_of_lt_of_le (prior.1 slot role old) (count_attempt_mono query before.counts role)
    · rw [count_attempt_hit query before.counts role new]
      omega
  · intro bad
    change ∃ role, 2 ≤ countAttempt query before.counts role
    change before.violation || !decide (FreshAttempt query before.world) = true at bad
    simp only [Bool.or_eq_true] at bad
    rcases bad with old | new
    · obtain ⟨role, twice⟩ := prior.2 old
      exact ⟨role, twice.trans (count_attempt_mono query before.counts role)⟩
    · by_cases fresh : FreshAttempt query before.world
      · simp only [fresh, decide_true, Bool.not_true, Bool.false_eq_true] at new
      · exact not_fresh_count query before.world before.counts prior.1 fresh

/-- Freshness is derived at every monitored prefix from physical marker origin and a whole-run bound on internally counted attempts. This generic composition fact introduces no client premise; its two local obligations are supplied by the actual World and source invariants. -/
theorem attempts_preserve_invariant {n : Nat} {ι KemSK Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) Value) (before : AttemptState n)
    (prior : UsedCounts before.world before.counts)
    (bad : before.violation = true → ∃ role, 2 ≤ before.counts role) :
    ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before),
      UsedCounts result.2.world result.2.counts ∧ (result.2.violation = true → ∃ role, 2 ≤ result.2.counts role) := by
  exact simulateQ_run_preserves_inv_of_query (attemptWorld setup codec route) AttemptInvariant
    (fun query state held result reached => attempt_step_invariant setup codec route query (guarded_used_origin setup codec route query) state held result reached)
    work before ⟨prior, bad⟩

/-- The actual initial World has no used marker, no issued attempt and no monitor failure. -/
def initialAttempts (n : Nat) : AttemptState n := ⟨PqxdhRecordLiftWorld.initial, fun _ => 0, false⟩

/-- Once the actual source supplies its internal one-attempt bound, the monitor has no violation on any supported complete run. The same full reply and physical World are retained. -/
theorem attempts_no_violation {n : Nat} {ι KemSK Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) Value) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route) work).run (initialAttempts n)))
    (bounded : ∀ role, result.2.counts role ≤ 1) : result.2.violation = false := by
  have initialUsed : UsedCounts (initialAttempts n).world (initialAttempts n).counts := by
    intro slot role used
    simp only [initialAttempts, PqxdhRecordLiftWorld.initial, Bool.false_eq_true] at used
  have initialBad : (initialAttempts n).violation = true → ∃ role, 2 ≤ (initialAttempts n).counts role := by
    intro bad
    cases bad
  have facts := attempts_preserve_invariant setup codec route work (initialAttempts n) initialUsed initialBad result reached
  cases bad : result.2.violation with
  | false => rfl
  | true =>
    obtain ⟨role, twice⟩ := facts.2 bad
    have once := bounded role
    omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_preserve_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_preserve_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_preserve_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_used_origin]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_no_violation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_no_violation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_no_violation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_used_origin]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_world_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_world_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_world_projection includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_mono includes [BeaconcryptCore.Computational.CborRecordWorldSimulation.guarded]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_used_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_used_origin

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_used_origin includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.resolve_hidden_facts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_bound includes [BeaconcryptCore.Computational.CborRecordWorldSimulation.guarded]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_free includes [BeaconcryptCore.Computational.CborRecordWorldSimulation.guarded]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hiddenAttempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hiddenAttempt

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hiddenAttempt excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.countAttempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.countAttempt

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.countAttempt excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.UsedCounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.UsedCounts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.UsedCounts excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FreshAttempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FreshAttempt

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FreshAttempt excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptWorld includes [BeaconcryptCore.Computational.CborRecordWorldSimulation.guarded]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.initialAttempts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.initialAttempts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.initialAttempts excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fresh_attempt_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fresh_attempt_server

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fresh_attempt_server excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fresh_attempt_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fresh_attempt_beacon

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fresh_attempt_beacon excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AttemptCounts' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AttemptCounts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AttemptState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AttemptState
