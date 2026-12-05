-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExperiment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityValueGuards
/-! Controls for the initial-payload left-or-right endpoint `InitialPayloadSecurity.lor`. They check that its experiment, eligibility event and target coordinates detect the failures they are meant to exclude, and that its eligibility is reachable. They are statements about the actual initialized source execution, its private trace and its public prefix; none is a security result, and the insecure control fixtures stay confined to this leaf module.

The generic part works for every configuration and every adversary. `interpreter_selected` describes one interpreted query: it leaves the frozen challenge receipt unchanged, or it is the first admitted challenge and freezes a receipt that carries the interpreter's own bit and both public alternatives on every source outcome. Support invariants over whole runs follow from it: a frozen receipt survives every later query, source failure and divergence (`receipt_fixed`, `eligibility_fixed`); a client whose challenges are all inadmissible never dispatches (`refused_none`); and a client whose challenges use fixed alternatives can only freeze a receipt with those alternatives and the true bit (`fixed_receipt`). These give the experiment-level controls by a congruence of the experiment's decisions on the support of the actual execution.

- C1 and C2 (negative): a variant monitor that exposes the selected Build input (`inputView`) or the plaintext-carrying canonical Finish reply of the challenge record (`finishView`, the production observation of `InitialPayloadInterface.canonical_finish`) lets the guesser recover the bit. The centered advantage of the variant (`variantAdvantage`, normalized like `InitialPayloadExperiment.advantage`) is then exactly half the eligibility probability (`leak_advantage`), which is positive for the control client on the literal initialized source (`input_leak`, `finish_leak`). At the interface, the canonical Finish observation separates two plaintexts while the initial-payload interface does not (`finish_exposure`). The existing control client cannot complete an honest Build and Finish, because the control's peer reservation refuses Build after dispatch, so the C1 variant reads the record's application from the frozen receipt instead of from an executed Finish.
- C3 (negative): unequal or empty alternatives are refused before any source callback, with only the public refusal logged (`unequal_refused`, `empty_refused`). An adversary with only such challenges has eligibility, guessing probability and advantage zero (`refused_games`); so do the control client's unequal-length and empty variants on the literal source (`refused_control`).
- C4 (negative): a target whose accepted keys are published by no created owner fails the public eligibility event (`attacker_recipient`, `attacker_ineligible`), for example an accept with no prior Create (`uncreated_ineligible`).
- C6 (negative): with a parsed but rejected accept before the target, the parsed-accept ordinal is 1 while the session handle is 0, so the parsed-accept coordinate differs from the handle (`rejected_accept_ordinal`, `rejected_accept_instance`), and any target the picker selects carries that coordinate (`rejected_accept_pick`, a conditional statement: on this Create-free prefix the picker selects nothing); an unparsable rejected accept is not counted (`unparsed_accept_ordinal`).
- C7 (positive): the unchanged eligibility event is reachable for each bit and in the endpoint's sampled eligibility game (`reachable_eligible`, `eligible_positive`).
- C8 (positive): eligibility is fixed at dispatch, is the same for both hidden bits, and is kept after source failure and later queries (`admitted_eligible`, `eligibility_fixed`).

C5 (a value guard invalidated by a changed route) is the reviewed negative control `var/initial-payload-security-negative-control.lean`, and C9 is covered by the include and exclude guards of `InitialPayloadSecurityValueGuards`. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec OrdinarySpec Admissible Entry)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private Dispatch dispatch interpreter challenge)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (eligible PublicJ PublicTarget designationPrefix)
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run)
open RegistrationNativePlatformPublicAdapterStore (Store)

/-- The challenge class admitted by a predicate on its two public alternatives; ordinary commands are unrestricted. -/
def challengesIn (accepted : Slice U8 → Slice U8 → Prop) : Spec.Domain → Prop
  | .inl _ => True
  | .inr (.build _ left right) => accepted left right

private theorem allQueries_true {A I : Type} {spec : OracleSpec I} (work : OracleComp spec A) :
    work.AllQueriesSatisfy fun _ => True := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih => exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩

section Runtime
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R X A : Type}

private theorem support_invariant {I : Type} {spec : OracleSpec I}
    (impl : QueryImpl spec (M n KemSK R (X × Private R))) (good : Private R → Prop) (allowed : I → Prop)
    (step : ∀ query (before : Store n KemSK R (X × Private R)), allowed query → good before.backend.2.2 →
      ∀ result ∈ support (run (impl query) before), good result.2.2.2)
    (work : OracleComp spec A) (bounded : work.AllQueriesSatisfy allowed)
    (before : Store n KemSK R (X × Private R)) (initial : good before.backend.2.2) :
    ∀ result ∈ support (run (simulateQ impl work) before), good result.2.2.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    intro result supported
    rw [simulateQ_pure, RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure, support_pure,
      Set.mem_singleton_iff] at supported
    subst supported
    exact initial
  | query_bind query next ih =>
    obtain ⟨now, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp bounded
    intro result supported
    rw [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      mem_support_bind_iff] at supported
    obtain ⟨first, firstSupported, rest⟩ := supported
    have firstGood := step query before now initial first firstSupported
    rcases first with ⟨outcome, backend⟩
    cases outcome with
    | ok pair => exact ih pair.1 (later pair.1) _ firstGood result rest
    | fail error =>
      rw [support_pure, Set.mem_singleton_iff] at rest
      subst rest
      exact firstGood
    | div =>
      rw [support_pure, Set.mem_singleton_iff] at rest
      subst rest
      exact firstGood

private theorem ordinary_selected
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (query : OrdinarySpec.Domain) (before : Store n KemSK R (X × Private R)) :
    ∀ result ∈ support (run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary source query) before),
      result.2.2.2.selected = before.backend.2.2.selected := by
  intro result supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  rcases inner with ⟨outcome, backend⟩
  cases outcome <;> rfl

private theorem refused_selected
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (session : Nat) (left right : Slice U8) (before : Store n KemSK R (X × Private R))
    (rejected : ¬(!before.backend.2.2.selected.isSome ∧ Admissible left right)) :
    ∀ result ∈ support (run (challenge source bit session left right) before),
      result.2.2.2.selected = before.backend.2.2.selected := by
  intro result supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused source bit session left right before
    rejected, support_pure, Set.mem_singleton_iff] at supported
  subst supported
  rfl

private theorem admitted_selected
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (session : Nat) (left right : Slice U8) (before : Store n KemSK R (X × Private R))
    (admitted : !before.backend.2.2.selected.isSome ∧ Admissible left right) :
    ∀ result ∈ support (run (challenge source bit session left right) before),
      result.2.2.2.selected = some ⟨session, left, right, bit,
        RegistrationNativePlatformPublicAdapterSourceRuntime.objects before, before.backend.2.2.transcript⟩ := by
  intro result supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted source bit session left right before
    admitted, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  rcases inner with ⟨outcome, backend⟩
  cases outcome with
  | ok pair => rfl
  | fail error => rfl
  | div => rfl

/-- One interpreted query either leaves the challenge receipt unchanged or is the first admitted challenge, which freezes a receipt carrying the interpreter's own bit and both public alternatives on every source outcome. -/
theorem interpreter_selected
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (query : Spec.Domain) (before : Store n KemSK R (X × Private R)) :
    ∀ result ∈ support (run (interpreter source bit query) before),
      result.2.2.2.selected = before.backend.2.2.selected ∨
        ∃ session left right, query = .inr (.build session left right) ∧ before.backend.2.2.selected = none ∧
          Admissible left right ∧ result.2.2.2.selected = some ⟨session, left, right, bit,
            RegistrationNativePlatformPublicAdapterSourceRuntime.objects before, before.backend.2.2.transcript⟩ := by
  intro result supported
  rcases query with query | ⟨session, left, right⟩
  · exact Or.inl (ordinary_selected source query before result supported)
  · by_cases admitted : (!before.backend.2.2.selected.isSome ∧ Admissible left right)
    · refine Or.inr ⟨session, left, right, rfl, ?_, admitted.2,
        admitted_selected source bit session left right before admitted result supported⟩
      cases selected : before.backend.2.2.selected with
      | none => rfl
      | some receipt => simp [selected] at admitted
    · exact Or.inl (refused_selected source bit session left right before admitted result supported)

/-- C8: once a receipt is frozen, every later ordinary command, repeated challenge, source failure or divergence keeps it. -/
theorem receipt_fixed
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (work : OracleComp Spec A) (before : Store n KemSK R (X × Private R)) (receipt : Dispatch R)
    (frozen : before.backend.2.2.selected = some receipt) :
    ∀ result ∈ support (run (simulateQ (interpreter source bit) work) before), result.2.2.2.selected = some receipt :=
  support_invariant (interpreter source bit) (fun trace => trace.selected = some receipt) (fun _ => True)
    (fun query current _ good result supported => by
      rcases interpreter_selected source bit query current result supported with same | ⟨_, _, _, _, empty, _, _⟩
      · exact same.trans good
      · rw [good] at empty
        cases empty)
    work (allQueries_true work) before frozen

/-- C3: a client whose challenges are all inadmissible never dispatches, on every supported source outcome. -/
theorem refused_none
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (work : OracleComp Spec A)
    (refusedOnly : work.AllQueriesSatisfy (challengesIn fun left right => ¬Admissible left right))
    (before : Store n KemSK R (X × Private R)) (empty : before.backend.2.2.selected = none) :
    ∀ result ∈ support (run (simulateQ (interpreter source bit) work) before), result.2.2.2.selected = none :=
  support_invariant (interpreter source bit) (fun trace => trace.selected = none) _
    (fun query current allowed good result supported => by
      rcases interpreter_selected source bit query current result supported with
        same | ⟨session, left, right, rfl, _, admissible, _⟩
      · exact same.trans good
      · exact absurd admissible allowed)
    work refusedOnly before empty

/-- A client whose challenges all use the fixed alternatives `first`, `second` can only freeze a receipt with exactly those alternatives and the interpreter's own bit. -/
theorem fixed_receipt
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (first second : Slice U8) (work : OracleComp Spec A)
    (fixedOnly : work.AllQueriesSatisfy (challengesIn fun left right => left = first ∧ right = second))
    (before : Store n KemSK R (X × Private R))
    (initial : ∀ receipt, before.backend.2.2.selected = some receipt →
      receipt.bit = bit ∧ receipt.left = first ∧ receipt.right = second) :
    ∀ result ∈ support (run (simulateQ (interpreter source bit) work) before),
      ∀ receipt, result.2.2.2.selected = some receipt →
        receipt.bit = bit ∧ receipt.left = first ∧ receipt.right = second :=
  support_invariant (interpreter source bit)
    (fun trace => ∀ receipt, trace.selected = some receipt →
      receipt.bit = bit ∧ receipt.left = first ∧ receipt.right = second) _
    (fun query current allowed good result supported receipt chosen => by
      rcases interpreter_selected source bit query current result supported with
        same | ⟨session, left, right, rfl, _, _, fresh⟩
      · exact good receipt (same.symm.trans chosen)
      · rw [fresh] at chosen
        cases chosen
        exact ⟨rfl, allowed.1, allowed.2⟩)
    work fixedOnly before initial


/-- C3 at the challenge: unequal-length alternatives are refused before any source callback; only the public refusal is logged and objects and backend are unchanged. -/
theorem unequal_refused
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (session : Nat) (left right : Slice U8) (before : Store n KemSK R (X × Private R))
    (different : (TranscriptAuthParts.absSlice left).length ≠ (TranscriptAuthParts.absSlice right).length) :
    run (challenge source bit session left right) before =
      pure (.ok (none, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        before.backend.1, before.backend.2.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record
          (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none)
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused source bit session left right before
    fun admitted => RegistrationNativePlatformPublicAdapterInitialPayloadInterface.unequal_not_admissible left right
      different admitted.2

/-- C3 at the challenge: an empty left alternative is refused in the same way. -/
theorem empty_refused
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (session : Nat) (left right : Slice U8) (before : Store n KemSK R (X × Private R))
    (empty : (TranscriptAuthParts.absSlice left).length = 0) :
    run (challenge source bit session left right) before =
      pure (.ok (none, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        before.backend.1, before.backend.2.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record
          (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none)
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused source bit session left right before
    fun admitted => RegistrationNativePlatformPublicAdapterInitialPayloadInterface.empty_not_admissible left right
      empty admitted.2

/-- C8 at the challenge: on every source outcome of an admitted challenge, including failure and divergence, the eligibility bit is that of the dispatch receipt, and it is the same for the opposite hidden bit. -/
theorem admitted_eligible {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (session : Nat) (left right : Slice U8) (before : Store n KemSK R (X × Private R))
    (admitted : !before.backend.2.2.selected.isSome ∧ Admissible left right) :
    ∀ result ∈ support (run (challenge source bit session left right) before),
      eligible crypto codec result.2.2.2 = eligible crypto codec (dispatch session left right (!bit)
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) := by
  intro result supported
  unfold eligible
  rw [admitted_selected source bit session left right before admitted result supported]
  rfl

/-- C8 over a whole run: once frozen, the eligibility bit survives every later query and every source outcome. -/
theorem eligibility_fixed {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (source : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R X))
    (bit : Bool) (work : OracleComp Spec A) (before : Store n KemSK R (X × Private R)) (receipt : Dispatch R)
    (frozen : before.backend.2.2.selected = some receipt) :
    ∀ result ∈ support (run (simulateQ (interpreter source bit) work) before),
      eligible crypto codec result.2.2.2 = eligible crypto codec before.backend.2.2 := by
  intro result supported
  unfold eligible
  rw [receipt_fixed source bit work before receipt frozen result supported, frozen]

end Runtime

private theorem half_mass (mass : ℝ≥0∞) (finite : mass ≠ ⊤) :
    ENNReal.ofReal |mass.toReal - (1/2 : ℝ) * mass.toReal| = 2⁻¹ * mass := by
  have rewrite : mass.toReal - (1/2 : ℝ) * mass.toReal = (2⁻¹ * mass).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  rw [rewrite, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) finite)]

private theorem mass_ne_top (work : ProbComp Bool) : 𝒟[work] {true} ≠ ⊤ := by
  rw [← prEvent_eq_evalDist_singleton]
  exact prEvent_ne_top _

/-- The C2 guess: the leaked Build input is the right alternative. -/
def inputGuess (second : Slice U8) (view : List Entry × Option Pqxdh.Bytes) : Bool :=
  decide (view.2 = some (TranscriptAuthParts.absSlice second))

/-- The C1 guess: the canonical Finish reply carries the right alternative as its plaintext. -/
def finishGuess (second : Slice U8) (view : Option (Option Pqxdh.Bytes)) : Bool :=
  decide (view = some (some (TranscriptAuthParts.absSlice second)))

/-- C1 at the interface: the canonical production observation separates two distinct Finish plaintexts, while the initial-payload interface returns the same success bit for both. -/
theorem finish_exposure (owner : Nat) (raw : Pqxdh.Bytes) (privateRaw : Slice U8) (first second : Pqxdh.Bytes)
    (distinct : first ≠ second) :
    RegistrationNativeInterface.project .P (.inl (.inr (.finish owner raw))) (some first) ≠
      RegistrationNativeInterface.project .P (.inl (.inr (.finish owner raw))) (some second) ∧
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project (.inr (.finish owner privateRaw)) (some first) =
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project (.inr (.finish owner privateRaw))
        (some second) := by
  refine ⟨?_, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.finish_private owner privateRaw first second⟩
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.canonical_finish,
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.canonical_finish]
  exact fun same => distinct (Option.some.inj same)

/-- C4: a challenge target whose accepted keys are published by no created owner of its frozen prefix fails the public eligibility event. -/
theorem attacker_recipient {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget)
    (unpublished : ∀ accepted keys owner, PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys →
      owner < (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length →
      ¬ PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.before) accepted keys.2.pqKey owner) :
    ¬ PublicJ crypto codec target := by
  rintro ⟨_, accepted, keys, owner, _, verified, created, published⟩
  exact unpublished accepted keys owner verified created published

/-- C4 concrete prefix: an accept with no prior honest Create (an attacker-chosen recipient) is never eligible. -/
theorem uncreated_ineligible {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (session : Nat) (raw : Slice U8) :
    ¬ PublicJ crypto codec ⟨session, true, [⟨.inl (.inr (.accept raw)), some session⟩]⟩ := by
  refine attacker_recipient crypto codec _ fun accepted keys owner _ created => ?_
  simp [designationPrefix, RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry,
    PqxdhDeploymentTranscript.summarize, PqxdhDeploymentTranscript.step, PqxdhDeploymentTranscript.stepCommand,
    PqxdhDeploymentTranscript.Summary.empty] at created

/-- C6: with a parsed but rejected accept before the challenged session's accept, the parsed-accept ordinal is 1, independently of the session handle. -/
theorem rejected_accept_ordinal (wire : RegistrationNativeWire.Wire) (rejected targetRaw : Slice U8) (handle : Nat)
    (parsed : (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice rejected)).isSome) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
      (designationPrefix [⟨.inl (.inr (.accept rejected)), none⟩, ⟨.inl (.inr (.accept targetRaw)), some handle⟩])
      handle = some 1 := by
  simp [RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.returns,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parses, designationPrefix,
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, parsed]

/-- C6, unparsable variant: an unparsable rejected accept is not counted, so the ordinal (0) differs from the raw accept position (1). -/
theorem unparsed_accept_ordinal (wire : RegistrationNativeWire.Wire) (rejected targetRaw : Slice U8) (handle : Nat)
    (unparsed : RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice rejected) = none) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
      (designationPrefix [⟨.inl (.inr (.accept rejected)), none⟩, ⟨.inl (.inr (.accept targetRaw)), some handle⟩])
      handle = some 0 := by
  simp [RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.returns,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parses, designationPrefix,
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, unparsed]

/-- C6 at the picker, conditional form: whenever the picker selects a target on that prefix, its accept coordinate is 1, never the handle 0. This prefix has no Create, so the picker finds no owner and selects nothing there; the statement only transports the ordinal through `pick_parsed`, and the non-vacuous C6 facts are `rejected_accept_ordinal` and `rejected_accept_instance`. -/
theorem rejected_accept_pick (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (rejected targetRaw : Slice U8)
    (parsed : (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice rejected)).isSome)
    (t : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.Target budget)
    (chosen : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick crypto wire budget
      ⟨0, true, [⟨.inl (.inr (.accept rejected)), none⟩, ⟨.inl (.inr (.accept targetRaw)), some 0⟩]⟩ = some t) :
    t.1.val = 1 ∧ t.1.val ≠ 0 := by
  have ordinal := RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_parsed crypto wire budget _ t chosen
  rw [rejected_accept_ordinal wire rejected targetRaw 0 parsed] at ordinal
  have one : t.1.val = 1 := (Option.some.inj ordinal).symm
  exact ⟨one, by omega⟩

private def closedWire : RegistrationNativeWire.Wire where
  decodeInit := fun bytes => match bytes with
    | [] => none
    | _ :: _ => some ⟨default, default, default, default⟩
  encodeInit := fun _ => .None
  decodeResponse := fun _ => none
  encodeResponse := fun _ => .None
  parseFrame := fun _ => none
  frameWrite := fun _ => none

/-- C6 is not vacuous: some closed wire parses the rejected one-byte accept, so the ordinal 1 differs from handle 0. -/
theorem rejected_accept_instance : ∃ (wire : RegistrationNativeWire.Wire) (rejected targetRaw : Slice U8),
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
      (designationPrefix [⟨.inl (.inr (.accept rejected)), none⟩, ⟨.inl (.inr (.accept targetRaw)), some 0⟩]) 0 =
        some 1 := by
  refine ⟨closedWire, RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.right,
    rejected_accept_ordinal _ _ _ _ ?_⟩
  have length : (TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left).length = 1 := by
    decide
  unfold RegistrationNativeWire.readInit
  have fits : (TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left).length ≤
      CborSizing.maxMessageSize := by
    rw [length]
    decide
  simp only [fits, ↓reduceIte]
  cases bytes : TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left with
  | nil => rw [bytes] at length; cases length
  | cons head tail => rfl

section Views
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- C2 variant monitor: the public transcript followed by the selected Build input recorded in the frozen dispatch receipt. -/
def inputView {R : Type} (trace : Private R) : List Entry × Option Pqxdh.Bytes :=
  (trace.transcript, trace.selected.map fun receipt =>
    TranscriptAuthParts.absSlice (if receipt.bit then receipt.right else receipt.left))

/-- C1 variant monitor: the production observation's canonical Finish reply for the challenge record, carrying the record's application, which is the selected Build input (`InitialPayloadInterface.canonical_finish`). -/
def finishView {R : Type} (owner : Nat) (raw : Pqxdh.Bytes) (trace : Private R) : Option (Option Pqxdh.Bytes) :=
  (inputView trace).2.map fun application =>
    RegistrationNativeInterface.project .P (.inl (.inr (.finish owner raw))) (some application)

/-- The selected input of a receipt with distinct fixed alternatives reveals its bit. -/
theorem input_recovers {R : Type} (first second : Slice U8)
    (distinct : TranscriptAuthParts.absSlice first ≠ TranscriptAuthParts.absSlice second)
    (trace : Private R) (receipt : Dispatch R) (chosen : trace.selected = some receipt)
    (left : receipt.left = first) (right : receipt.right = second) :
    inputGuess second (inputView trace) = receipt.bit := by
  simp only [inputGuess, inputView, chosen, Option.map_some, left, right]
  cases receipt.bit <;> simp [distinct]

/-- The canonical Finish reply for the selected application reveals the bit as well. -/
theorem finish_recovers {R : Type} (owner : Nat) (raw : Pqxdh.Bytes) (first second : Slice U8)
    (distinct : TranscriptAuthParts.absSlice first ≠ TranscriptAuthParts.absSlice second)
    (trace : Private R) (receipt : Dispatch R) (chosen : trace.selected = some receipt)
    (left : receipt.left = first) (right : receipt.right = second) :
    finishGuess second (finishView owner raw trace) = receipt.bit := by
  unfold finishGuess finishView inputView
  rw [chosen]
  change decide (some (some (TranscriptAuthParts.absSlice (if receipt.bit then receipt.right else receipt.left))) =
    some (some (TranscriptAuthParts.absSlice second))) = receipt.bit
  rw [left, right]
  cases receipt.bit <;> simp [distinct]

/-- C4 on a trace: such a frozen receipt makes the endpoint's eligibility bit false. -/
theorem attacker_ineligible {R Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (trace : Private R) (receipt : Dispatch R)
    (chosen : trace.selected = some receipt)
    (unpublished : ∀ accepted keys owner, PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys →
      owner < (PqxdhDeploymentTranscript.summarize (designationPrefix receipt.publicBefore)).owners.length →
      ¬ PqxdhDeploymentTranscript.Publishes codec (designationPrefix receipt.publicBefore) accepted keys.2.pqKey owner) :
    eligible crypto codec trace = false := by
  simp only [eligible, chosen, Option.any_some, decide_eq_false_iff_not]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public]
  exact attacker_recipient crypto codec _ unpublished

end Views

section Profile
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)

local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "Output" => RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK ×
  RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))

private theorem profile_congr (bit : Bool) (first second : RegistrationNativeExperiment.Public → Output → Bool)
    (good : Private R → Prop) (initial : good {})
    (invariant : ∀ created publication
      (before : Store n KemSK R (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
        (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))),
      good before.backend.2.2 →
      ∀ output ∈ support (run (simulateQ (interpreter (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter
        configuration created) bit) (adversary publication)) before), good output.2.2.2)
    (agree : ∀ publication (output : Output), good output.2.2.2 → first publication output = second publication output)
    (previous : P) :
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex
      identifier rng bit adversary first).run' previous] =
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration identityIndex
      identifier rng bit adversary second).run' previous] := by
  rw [StateT.run'_eq, StateT.run'_eq]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile
  simp only [StateT.run, map_bind]
  apply evalDist_bind_congr_of_support
  intro packet _
  split
  · rfl
  · rename_i ready _
    rw [Functor.map_map, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    apply evalDist_bind_congr_of_support
    intro output supported
    have same := agree ready.initial.public output (invariant ready.initial.created ready.initial.public
      (RegistrationNativePlatformPublicAdapterInitialPayloadExecution.initial packet.val.2 ready previous) initial
      output supported)
    simp only [Function.comp_apply, same]

private theorem sampled_congr (first second : RegistrationNativeExperiment.Public → Bool → Output → Bool)
    (good : Bool → Private R → Prop) (initial : ∀ bit, good bit {})
    (invariant : ∀ bit created publication
      (before : Store n KemSK R (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
        (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))),
      good bit before.backend.2.2 →
      ∀ output ∈ support (run (simulateQ (interpreter (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter
        configuration created) bit) (adversary publication)) before), good bit output.2.2.2)
    (agree : ∀ bit publication (output : Output), good bit output.2.2.2 →
      first publication bit output = second publication bit output)
    (previous : P) :
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n := n) configuration identityIndex
      identifier rng adversary first).run' previous] =
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n := n) configuration identityIndex
      identifier rng adversary second).run' previous] := by
  rw [StateT.run'_eq, StateT.run'_eq]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile
  simp only [StateT.run, map_bind]
  apply evalDist_bind_congr_of_support
  intro bit _
  exact profile_congr configuration identityIndex identifier rng adversary bit _ _ (good bit) (initial bit)
    (invariant bit) (agree bit) previous

private theorem sampled_false (previous : P) :
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n := n) configuration identityIndex
      identifier rng adversary (fun _ _ (_ : Output) => false)).run' previous] {true} = 0 := by
  have absent : true ∉ support ((RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n := n)
      configuration identityIndex identifier rng adversary (fun _ _ (_ : Output) => false)).run' previous) := by
    rw [StateT.run'_eq, support_map]
    rintro ⟨value, supported, chosen⟩
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile at supported
    simp only [StateT.run, mem_support_bind_iff] at supported
    obtain ⟨bit, _, supported⟩ := supported
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile at supported
    simp only [mem_support_bind_iff] at supported
    obtain ⟨packet, _, supported⟩ := supported
    split at supported
    · rw [support_pure, Set.mem_singleton_iff] at supported
      subst supported
      cases chosen
    · rw [support_map] at supported
      obtain ⟨output, _, rfl⟩ := supported
      cases chosen
  by_contra nonzero
  exact absent ((mem_support_iff_evalDist_singleton_pos _ true).mpr (pos_iff_ne_zero.mpr nonzero))

/-- The variant experiment's guessing game: the guesser reads `observe` of the private trace (a variant monitor) instead of the adversary's answer. Eligibility is the unchanged frozen pre-Build event. -/
noncomputable def variantGame {O : Type} (observe : Private R → O) (guess : O → Bool) : StateT P ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile (n := n) configuration identityIndex
    identifier rng adversary (fun _ bit output =>
      eligible setup.source.crypto codec output.2.2.2 && decide (guess (observe output.2.2.2) = bit))

/-- The centered advantage of a variant monitor, with the same normalization as `InitialPayloadExperiment.advantage`. -/
noncomputable def variantAdvantage {O : Type} (observe : Private R → O) (guess : O → Bool) (previous : P) : ℝ≥0∞ :=
  ENNReal.ofReal |(𝒟[(variantGame (n := n) configuration identityIndex identifier rng adversary observe guess).run'
      previous] {true}).toReal -
    (1/2 : ℝ) * (𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration
      identityIndex identifier rng adversary).run' previous] {true}).toReal|

/-- A variant monitor from which the selected alternative can be read makes the variant guessing probability equal to the eligibility probability, for every adversary whose challenges use fixed alternatives. -/
theorem leak_game (first second : Slice U8)
    (fixedOnly : ∀ publication,
      (adversary publication).AllQueriesSatisfy (challengesIn fun left right => left = first ∧ right = second))
    {O : Type} (observe : Private R → O) (guess : O → Bool)
    (recovers : ∀ (trace : Private R) (receipt : Dispatch R), trace.selected = some receipt →
      receipt.left = first → receipt.right = second → guess (observe trace) = receipt.bit)
    (previous : P) :
    𝒟[(variantGame (n := n) configuration identityIndex identifier rng adversary observe guess).run' previous] =
      𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration identityIndex
        identifier rng adversary).run' previous] := by
  unfold variantGame RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame
  refine sampled_congr configuration identityIndex identifier rng adversary _ _
    (fun bit trace => ∀ receipt, trace.selected = some receipt →
      receipt.bit = bit ∧ receipt.left = first ∧ receipt.right = second)
    (fun _ receipt chosen => by cases chosen)
    (fun bit created publication before good =>
      fixed_receipt _ bit first second (adversary publication) (fixedOnly publication) before good)
    (fun bit publication output good => ?_) previous
  cases chosen : output.2.2.2.selected with
  | none => simp [eligible, chosen]
  | some receipt =>
    obtain ⟨bitEq, leftEq, rightEq⟩ := good receipt chosen
    rw [recovers _ receipt chosen leftEq rightEq, bitEq]
    simp

/-- The centered advantage of such a variant is exactly half the eligibility probability. -/
theorem leak_advantage (first second : Slice U8)
    (fixedOnly : ∀ publication,
      (adversary publication).AllQueriesSatisfy (challengesIn fun left right => left = first ∧ right = second))
    {O : Type} (observe : Private R → O) (guess : O → Bool)
    (recovers : ∀ (trace : Private R) (receipt : Dispatch R), trace.selected = some receipt →
      receipt.left = first → receipt.right = second → guess (observe trace) = receipt.bit)
    (previous : P) :
    variantAdvantage (n := n) configuration identityIndex identifier rng adversary observe guess previous =
      2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration
        identityIndex identifier rng adversary).run' previous] {true} := by
  unfold variantAdvantage
  rw [leak_game configuration identityIndex identifier rng adversary first second fixedOnly observe guess recovers previous]
  exact half_mass _ (mass_ne_top _)

/-- C3: if every challenge of the adversary is inadmissible (unequal or empty), the eligibility and guessing probabilities and the centered advantage of the actual experiment are zero. -/
theorem refused_games (guess : RegistrationNativeExperiment.Public → A → Bool)
    (refusedOnly : ∀ publication,
      (adversary publication).AllQueriesSatisfy (challengesIn fun left right => ¬Admissible left right))
    (previous : P) :
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration identityIndex
      identifier rng adversary).run' previous] {true} = 0 ∧
    𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := n) configuration identityIndex
      identifier rng adversary guess).run' previous] {true} = 0 ∧
    RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.advantage (n := n) configuration identityIndex
      identifier rng adversary guess previous = 0 := by
  have none_good : ∀ bit created publication
      (before : Store n KemSK R (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
        (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))),
      before.backend.2.2.selected = none →
      ∀ output ∈ support (run (simulateQ (interpreter (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter
        configuration created) bit) (adversary publication)) before), output.2.2.2.selected = none :=
    fun bit created publication before empty =>
      refused_none _ bit (adversary publication) (refusedOnly publication) before empty
  have eligibleZero : 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n)
      configuration identityIndex identifier rng adversary).run' previous] {true} = 0 := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame
    rw [sampled_congr configuration identityIndex identifier rng adversary _ (fun _ _ _ => false)
      (fun _ trace => trace.selected = none) (fun _ => rfl) none_good
      (fun bit publication output empty => by simp [eligible, empty]) previous]
    exact sampled_false configuration identityIndex identifier rng adversary previous
  have guessingZero : 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := n)
      configuration identityIndex identifier rng adversary guess).run' previous] {true} = 0 := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame
    rw [sampled_congr configuration identityIndex identifier rng adversary _ (fun _ _ _ => false)
      (fun _ trace => trace.selected = none) (fun _ => rfl) none_good
      (fun bit publication output empty => by
        simp [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligibleCorrect, eligible, empty])
      previous]
    exact sampled_false configuration identityIndex identifier rng adversary previous
  refine ⟨eligibleZero, guessingZero, ?_⟩
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.advantage
  rw [eligibleZero, guessingZero]
  simp

end Profile

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard

local notation "controlLeft" => RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left
local notation "controlRight" => RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.right
local notation "controlClient" => RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client

/-- The public control client of `InitialPayloadControlClient` with its two challenge alternatives as parameters. -/
noncomputable def clientWith (first second : Slice U8) (publication : RegistrationNativeExperiment.Public) :
    OracleComp Spec Bool := do
  let created ← Spec.query (.inl (.inr (.create (array 32#usize publication.identity.ed25519).to_slice
    publication.mldsaPublic.to_slice publication.serverKeyId)))
  match created with
  | none => pure false
  | some owner =>
    let bundled ← Spec.query (.inl (.inr (.bundle owner)))
    match bundled with
    | none => pure false
    | some raw =>
      if fits : raw.length ≤ Usize.max then
        let accepted ← Spec.query (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits))))
        match accepted with
        | none => pure false
        | some session =>
          let _ ← Spec.query (.inr (.build session first second))
          pure true
      else pure false

/-- The existing control client is this shape at its equal-length nonempty alternatives. -/
theorem clientWith_control : clientWith controlLeft controlRight = controlClient := rfl

/-- The only challenge the parametric control client can issue uses its two fixed alternatives. -/
theorem clientWith_challenges (first second : Slice U8) (publication : RegistrationNativeExperiment.Public) :
    (clientWith first second publication).AllQueriesSatisfy
      (challengesIn fun left right => left = first ∧ right = second) := by
  unfold clientWith
  refine (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun created => ?_⟩
  rcases created with _ | owner
  · exact allQueriesSatisfy_pure _ _
  · refine (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun bundled => ?_⟩
    rcases bundled with _ | raw
    · exact allQueriesSatisfy_pure _ _
    · dsimp only
      split
      · refine (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun accepted => ?_⟩
        rcases accepted with _ | session
        · exact allQueriesSatisfy_pure _ _
        · exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨⟨rfl, rfl⟩, fun _ => allQueriesSatisfy_pure _ _⟩
      · exact allQueriesSatisfy_pure _ _

private theorem control_distinct :
    TranscriptAuthParts.absSlice controlLeft ≠ TranscriptAuthParts.absSlice controlRight := by
  decide

private theorem control_fixed (publication : RegistrationNativeExperiment.Public) :
    (controlClient publication).AllQueriesSatisfy
      (challengesIn fun left right => left = controlLeft ∧ right = controlRight) := by
  rw [← clientWith_control]
  exact clientWith_challenges _ _ publication

/-- C7: the unchanged eligibility event of the literal initialized source has positive probability for each bit. -/
theorem reachable_eligible (bit : Bool) :
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := 1)
      configuration 0 0#u64 () bit controlClient
      (fun _ output => eligible crypto (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.eraseOutcome output).2.2.2)).run' ()] {true} :=
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.source_positive bit

/-- C7 at the endpoint's own game: the eligibility probability that `InitialPayloadSecurity.lor` compares against is positive for the control client. -/
theorem eligible_positive : 0 < 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := 1)
    configuration 0 0#u64 () controlClient).run' ()] {true} := by
  apply (mem_support_iff_evalDist_singleton_pos _ true).mp
  have reached := (mem_support_iff_evalDist_singleton_pos _ true).mpr (reachable_eligible true)
  rw [StateT.run'_eq, support_map] at reached ⊢
  obtain ⟨output, supported, first⟩ := reached
  refine ⟨output, ?_, first⟩
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile
  change output ∈ support (do
    let bit ← $ᵗ Bool
    _)
  rw [mem_support_bind_iff]
  exact ⟨true, by simp, supported⟩

/-- C2: a variant monitor that appends the selected Build input to the public transcript gives the control client centered advantage exactly half the eligibility probability, which is positive. -/
theorem input_leak :
    variantAdvantage (n := 1) configuration 0 0#u64 () controlClient inputView (inputGuess controlRight) () =
      2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := 1)
        configuration 0 0#u64 () controlClient).run' ()] {true} ∧
    0 < variantAdvantage (n := 1) configuration 0 0#u64 () controlClient inputView (inputGuess controlRight) () := by
  have exact := leak_advantage (n := 1) configuration 0 0#u64 () controlClient controlLeft controlRight control_fixed
    inputView (inputGuess controlRight) (fun trace receipt chosen left right =>
      input_recovers controlLeft controlRight control_distinct trace receipt chosen left right) ()
  refine ⟨exact, ?_⟩
  rw [exact]
  exact ENNReal.mul_pos (by simp) eligible_positive.ne'

/-- C1: a variant monitor that returns the canonical (plaintext-carrying) Finish reply of the challenge record gives the control client centered advantage exactly half the eligibility probability, which is positive. -/
theorem finish_leak (owner : Nat) (raw : Pqxdh.Bytes) :
    variantAdvantage (n := 1) configuration 0 0#u64 () controlClient (finishView owner raw)
        (finishGuess controlRight) () =
      2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := 1)
        configuration 0 0#u64 () controlClient).run' ()] {true} ∧
    0 < variantAdvantage (n := 1) configuration 0 0#u64 () controlClient (finishView owner raw)
        (finishGuess controlRight) () := by
  have exact := leak_advantage (n := 1) configuration 0 0#u64 () controlClient controlLeft controlRight control_fixed
    (finishView owner raw) (finishGuess controlRight) (fun trace receipt chosen left right =>
      finish_recovers owner raw controlLeft controlRight control_distinct trace receipt chosen left right) ()
  refine ⟨exact, ?_⟩
  rw [exact]
  exact ENNReal.mul_pos (by simp) eligible_positive.ne'

/-- A two-byte alternative, unequal in length to the one-byte control alternatives. -/
def longSlice : Slice U8 := (Std.Array.repeat 2#usize 2#u8).to_slice
/-- The empty alternative. -/
def emptySlice : Slice U8 := (Std.Array.repeat 0#usize 1#u8).to_slice

/-- C3 on the literal initialized control source: the same client with unequal-length or with empty alternatives never reaches eligibility, so its guessing probability and centered advantage are zero for every guess. -/
theorem refused_control (guess : RegistrationNativeExperiment.Public → Bool → Bool) :
    (𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := 1)
        configuration 0 0#u64 () (clientWith controlLeft longSlice)).run' ()] {true} = 0 ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.advantage (n := 1)
        configuration 0 0#u64 () (clientWith controlLeft longSlice) guess () = 0) ∧
    (𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := 1)
        configuration 0 0#u64 () (clientWith emptySlice emptySlice)).run' ()] {true} = 0 ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.advantage (n := 1)
        configuration 0 0#u64 () (clientWith emptySlice emptySlice) guess () = 0) := by
  have unequal : ¬Admissible controlLeft longSlice := by decide
  have empty : ¬Admissible emptySlice emptySlice := by decide
  have first := refused_games (n := 1) configuration 0 0#u64 () (clientWith controlLeft longSlice) guess
    (fun publication => (clientWith_challenges _ _ publication).mono fun query allowed => by
      rcases query with _ | ⟨_, left, right⟩
      · trivial
      · obtain ⟨rfl, rfl⟩ := allowed
        exact unequal) ()
  have second := refused_games (n := 1) configuration 0 0#u64 () (clientWith emptySlice emptySlice) guess
    (fun publication => (clientWith_challenges _ _ publication).mono fun query allowed => by
      rcases query with _ | ⟨_, left, right⟩
      · trivial
      · obtain ⟨rfl, rfl⟩ := allowed
        exact empty) ()
  exact ⟨⟨first.1, first.2.2⟩, ⟨second.1, second.2.2⟩⟩

end Control


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls

namespace BeaconcryptCore.Computational
#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.input_leak includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.leak_advantage,
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.fixed_receipt,
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.interpreter_selected,
  RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted,
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.source_positive]

#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_leak includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.leak_advantage,
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_recovers,
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.source_positive]

#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_control includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_games,
  RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_none,
  RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused]

#guard_control_source_values RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.eligible_positive includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.source_positive,
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityInitialized.reachable]
end BeaconcryptCore.Computational

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.challengesIn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.challengesIn

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.interpreter_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.interpreter_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.receipt_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.receipt_fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.fixed_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.fixed_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.unequal_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.unequal_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.empty_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.empty_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.admitted_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.admitted_eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.eligibility_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.eligibility_fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.inputGuess' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.inputGuess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finishGuess' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finishGuess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_exposure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_exposure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.attacker_recipient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.attacker_recipient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.uncreated_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.uncreated_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.rejected_accept_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.rejected_accept_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.unparsed_accept_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.unparsed_accept_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.rejected_accept_pick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.rejected_accept_pick

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.rejected_accept_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.rejected_accept_instance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.inputView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.inputView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finishView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finishView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.input_recovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.input_recovers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_recovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_recovers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.attacker_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.attacker_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.variantGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.variantGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.variantAdvantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.variantAdvantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.leak_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.leak_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.leak_advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.leak_advantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_games' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_games

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.clientWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.clientWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.clientWith_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.clientWith_control

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.clientWith_challenges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.clientWith_challenges

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.reachable_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.reachable_eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.eligible_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.eligible_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.input_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.input_leak

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.finish_leak

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.longSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.longSlice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.emptySlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.emptySlice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurityControls.refused_control
