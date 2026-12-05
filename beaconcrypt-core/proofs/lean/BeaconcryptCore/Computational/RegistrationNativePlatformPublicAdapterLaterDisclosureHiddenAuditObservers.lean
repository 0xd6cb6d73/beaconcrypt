-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditRelation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.PqxdhServerAuthEntrySimulation

/-! The LR and APP observers read the shared public value and ledger plus presence at their declared handle sets. The generic observer and heterogeneous until-bad helpers keep their local relations explicit; concrete final instances discharge those conditions internally. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativeRecordPackage (View)
open PqxdhDeploymentInterface (Budget Handle Entry)
open RegistrationNativeLorCanonical (j w OnTests)
open RegistrationNativeLorEntropy (HiddenTests eligibleView winningView)
open RegistrationNativeLorRecordSecurity (recordObserver)
variable {n : Nat} {E Value : Type}

/-- The observer reads the common public result and only slot-presence bits in its declared handle set. It cannot inspect private environment or log coordinates. -/
def ReadsSlotPresence (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n E Value → Bool) : Prop :=
  ∀ first second,
    first.result.map (fun finished => finished.2.1) = second.result.map (fun finished => finished.2.1) →
    (∀ inner, first.result.map (fun finished => finished.2.1) = some inner →
      ∀ handle, handles inner handle → ((first.slots handle).isSome ↔ (second.slots handle).isSome)) →
    observe first = observe second

private theorem on_tests_presence_iff (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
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

private theorem lr_public_congr (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) (first second : View n E Value)
    (same : first.result.map (fun finished => finished.2.1) = second.result.map (fun finished => finished.2.1))
    (presence : ∀ inner, first.result.map (fun finished => finished.2.1) = some inner →
      j crypto wire serverKeyId budget filter target inner = true →
        OnTests crypto wire serverKeyId inner.2.ledger.transcript
          (fun handle => (first.slots handle).isSome ↔ (second.slots handle).isSome)) :
    recordObserver crypto wire serverKeyId budget filter guess target winning first =
      recordObserver crypto wire serverKeyId budget filter guess target winning second := by
  classical
  cases left : first.result with
  | none =>
    cases right : second.result with
    | none => simp [recordObserver, eligibleView, winningView, left, right]
    | some result => simp only [left, right, Option.map_none, Option.map_some, reduceCtorEq] at same
  | some a =>
    cases right : second.result with
    | none => simp only [left, right, Option.map_none, Option.map_some, reduceCtorEq] at same
    | some b =>
      have inner : a.2.1 = b.2.1 := Option.some.inj (by simpa only [left, right, Option.map_some] using same)
      rcases a with ⟨bornA, innerA, environmentA⟩
      rcases b with ⟨bornB, innerB, environmentB⟩
      simp only at inner
      cases inner
      cases eligible : j crypto wire serverKeyId budget filter target innerA with
      | false => simp [recordObserver, eligibleView, winningView, w, left, right, eligible]
      | true =>
        have tests : HiddenTests crypto wire serverKeyId (bornA, innerA, environmentA) first.slots ↔
            HiddenTests crypto wire serverKeyId (bornB, innerA, environmentB) second.slots :=
          and_congr Iff.rfl (on_tests_presence_iff crypto wire serverKeyId innerA.2.ledger.transcript _ _
            (presence innerA (by simp only [left, Option.map_some]) eligible))
        simp [recordObserver, eligibleView, winningView, left, right, propext tests]

theorem lr_reads_slots (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    ReadsSlotPresence (n := n) (E := E)
      (fun inner handle => j crypto wire serverKeyId budget filter target inner = true ∧
        ∃ before entry after left right, inner.2.ledger.transcript = before ++ entry :: after ∧
          entry.query = .inr (.test handle left right) ∧
          PqxdhRecordLiftIdeal.AdmittedTest crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId before handle left right)
      (recordObserver crypto wire serverKeyId budget filter guess target winning) := by
  intro first second same presence
  apply lr_public_congr crypto wire serverKeyId budget filter guess target winning first second same
  intro inner found eligible before entry after handle left right split query admitted
  exact presence inner found handle ⟨eligible, before, entry, after, left, right, split, query, admitted⟩

private theorem weighted_public_congr (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : Budget) (claim : Value → Option (Nat × Pqxdh.Bytes))
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) (first second : View n E Value)
    (same : first.result.map (fun finished => finished.2.1) = second.result.map (fun finished => finished.2.1))
    (presence : ∀ inner, first.result.map (fun finished => finished.2.1) = some inner →
      RegistrationNativeCanonicalSelector.selected crypto wire serverKeyId budget claim target inner.1 inner.2 = true →
      ∀ index guess entry, claim inner.1 = some (index, guess) → inner.2.ledger.fresh[index]? = some entry →
        ((first.slots entry.handle).isSome ↔ (second.slots entry.handle).isSome)) :
    (if winning then RegistrationNativeWeightedRecordView.winning crypto wire serverKeyId budget claim target
      else RegistrationNativeWeightedRecordView.selection crypto wire serverKeyId budget claim target) first =
    (if winning then RegistrationNativeWeightedRecordView.winning crypto wire serverKeyId budget claim target
      else RegistrationNativeWeightedRecordView.selection crypto wire serverKeyId budget claim target) second := by
  classical
  simp only [ite_apply]
  cases left : first.result with
  | none =>
    cases right : second.result with
    | none =>
      simp only [RegistrationNativeWeightedRecordView.winning, RegistrationNativeWeightedRecordView.selection,
        RegistrationNativeSelectedRecordTrace.viewSelected, RegistrationNativeSelectedRecordTrace.outcomeSelected,
        left, right, Option.elim_none, Bool.false_and]
    | some result => simp only [left, right, Option.map_none, Option.map_some, reduceCtorEq] at same
  | some a =>
    cases right : second.result with
    | none => simp only [left, right, Option.map_none, Option.map_some, reduceCtorEq] at same
    | some b =>
      have inner : a.2.1 = b.2.1 := Option.some.inj (by simpa only [left, right, Option.map_some] using same)
      rcases a with ⟨bornA, innerA, environmentA⟩
      rcases b with ⟨bornB, innerB, environmentB⟩
      simp only at inner
      cases inner
      have selection_same : RegistrationNativeWeightedRecordView.selection crypto wire serverKeyId budget claim target first =
          RegistrationNativeWeightedRecordView.selection crypto wire serverKeyId budget claim target second := by
        simp only [RegistrationNativeWeightedRecordView.selection, RegistrationNativeSelectedRecordTrace.viewSelected,
          RegistrationNativeSelectedRecordTrace.outcomeSelected, left, right, Option.elim_some]
      cases winning with
      | false => exact selection_same
      | true =>
        cases selected : RegistrationNativeCanonicalSelector.selected crypto wire serverKeyId budget claim target innerA.1 innerA.2 with
        | false =>
          simp only [ite_true, RegistrationNativeWeightedRecordView.winning, RegistrationNativeWeightedRecordView.selection,
            RegistrationNativeSelectedRecordTrace.viewSelected, RegistrationNativeSelectedRecordTrace.outcomeSelected,
            left, right, Option.elim_some, selected, Bool.false_and]
        | true =>
          have hits : RegistrationNativeRecordViewFresh.FreshHit claim first ↔ RegistrationNativeRecordViewFresh.FreshHit claim second := by
            constructor
            · rintro ⟨born, member, index, guess, entry, claimed, located, held, message⟩
              have born_eq : (bornA, innerA, environmentA) = born := by simpa only [left, Option.mem_some_iff] using member
              subst born
              refine ⟨(bornB, innerA, environmentB), ?_, index, guess, entry, claimed, located, ?_, message⟩
              · simp only [right, Option.mem_some_iff]
              · exact (presence innerA (by simp only [left, Option.map_some]) selected index guess entry claimed located).mp held
            · rintro ⟨born, member, index, guess, entry, claimed, located, held, message⟩
              have born_eq : (bornB, innerA, environmentB) = born := by simpa only [right, Option.mem_some_iff] using member
              subst born
              refine ⟨(bornA, innerA, environmentA), ?_, index, guess, entry, claimed, located, ?_, message⟩
              · simp only [left, Option.mem_some_iff]
              · exact (presence innerA (by simp only [left, Option.map_some]) selected index guess entry claimed located).mpr held
          simp only [ite_true, RegistrationNativeWeightedRecordView.winning, selection_same,
            RegistrationNativeRecordViewFresh.event, propext hits]

theorem app_reads_slots {ι KemSK Out : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (serverKeyId : U64)
    (budget : Budget) (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    ReadsSlotPresence (n := budget.cap 4 + budget.cap 5) (E := E)
      (fun inner handle =>
        RegistrationNativeCanonicalSelector.selected setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire)
          serverKeyId budget claim target inner.1 inner.2 = true ∧
        ∃ index guess entry, claim inner.1 = some (index, guess) ∧
          inner.2.ledger.fresh[index]? = some entry ∧ entry.handle = handle)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning) := by
  intro first second same presence
  apply weighted_public_congr setup.source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire)
    serverKeyId budget claim target winning first second same
  intro inner found selected index guess entry claimed located
  exact presence inner found entry.handle ⟨selected, index, guess, entry, claimed, located, rfl⟩

open OracleComp.ProgramLogic.Relational

private theorem event_of_coupling {α β γ : Type} (left : ProbComp α) (right : ProbComp β)
    (observeLeft : α → γ) (observeRight : β → γ) (badLeft : α → Prop) (badRight : β → Prop)
    (coupled : RelTriple left right (fun a b =>
      (observeLeft a = observeRight b ∧ (badLeft a ↔ badRight b)) ∨ (badLeft a ∧ badRight b)))
    (event : γ → Prop) :
    Pr{let a ← left}[event (observeLeft a)] ≤
      Pr{let b ← right}[event (observeRight b)] + Pr{let b ← right}[badRight b] := by
  refine (prEvent_le_of_relTriple coupled (q := fun b => event (observeRight b) ∨ badRight b) ?_).trans
    (prEvent_or_le right (fun b => event (observeRight b)) badRight)
  intro a b paired occurs
  rcases paired with ⟨same, _⟩ | ⟨_, bad⟩
  · exact Or.inl (same ▸ occurs)
  · exact Or.inr bad

/-- Heterogeneous coupled computations whose observations agree before the shared sticky bad flag differ by at most that flag's original left-side probability. -/
theorem distance_of_until_bad {α β γ : Type} (left : ProbComp α) (right : ProbComp β)
    (observeLeft : α → γ) (observeRight : β → γ) (badLeft : α → Prop) (badRight : β → Prop)
    (coupled : RelTriple left right (fun a b =>
      (observeLeft a = observeRight b ∧ (badLeft a ↔ badRight b)) ∨ (badLeft a ∧ badRight b))) :
    ENNReal.ofReal (discreteDistance (observeLeft <$> left) (observeRight <$> right)) ≤
      Pr{let a ← left}[badLeft a] := by
  classical
  let : MeasurableSpace γ := ⊤
  have reverse : RelTriple right left (fun b a =>
      (observeRight b = observeLeft a ∧ (badRight b ↔ badLeft a)) ∨ (badRight b ∧ badLeft a)) :=
    relTriple_post_mono (relTriple_symm coupled) fun _ _ paired => by
      rcases paired with ⟨same, flags⟩ | ⟨first, second⟩
      · exact Or.inl ⟨same.symm, flags.symm⟩
      · exact Or.inr ⟨second, first⟩
  have same_bad : Pr{let a ← left}[badLeft a] = Pr{let b ← right}[badRight b] := by
    apply le_antisymm
    · exact prEvent_le_of_relTriple coupled fun _ _ paired occurs => by
        rcases paired with ⟨_, flags⟩ | ⟨_, bad⟩
        · exact flags.mp occurs
        · exact bad
    · exact prEvent_le_of_relTriple reverse fun _ _ paired occurs => by
        rcases paired with ⟨_, flags⟩ | ⟨_, bad⟩
        · exact flags.mp occurs
        · exact bad
  rw [ofReal_discreteDistance_eq]
  unfold measureETVDist MeasureTheory.Measure.etvDist
  refine iSup_le fun event => ?_
  have left_mass := prEvent_eq_evalDist_of_discrete (observeLeft <$> left) (fun value => value ∈ event.1)
  have right_mass := prEvent_eq_evalDist_of_discrete (observeRight <$> right) (fun value => value ∈ event.1)
  simp only [Set.ofPred_mem_eq] at left_mass right_mass
  rw [← left_mass, ← right_mass, prEvent_map, prEvent_map]
  refine ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · rw [same_bad]
    exact event_of_coupling left right observeLeft observeRight badLeft badRight coupled (fun value => value ∈ event.1)
  · exact event_of_coupling right left observeRight observeLeft badRight badLeft reverse (fun value => value ∈ event.1)

/-- The stateful heterogeneous coupling theorem specializes to any permitted slot-reading observer. The local relation and query couplings must be constructed by the actual game proof. -/
theorem simulated_slot_observer_bound {ι α σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (first : QueryImpl spec (StateT σ₁ ProbComp)) (second : QueryImpl spec (StateT σ₂ ProbComp))
    (related : σ₁ → σ₂ → Prop) (badFirst : σ₁ → Prop) (badSecond : σ₂ → Prop)
    (keepsFirst : ∀ query state, badFirst state →
      ∀ result ∈ support ((first query).run state), badFirst result.2)
    (keepsSecond : ∀ query state, badSecond state →
      ∀ result ∈ support ((second query).run state), badSecond result.2)
    (step : ∀ query before₁ before₂, related before₁ before₂ →
      RelTriple ((first query).run before₁) ((second query).run before₂)
        (PqxdhServerAuthEntryFactor.UntilBad related badFirst badSecond))
    (work : OracleComp spec α) (before₁ : σ₁) (before₂ : σ₂) (start : related before₁ before₂)
    (flags : ∀ state₁ state₂, related state₁ state₂ → (badFirst state₁ ↔ badSecond state₂))
    (viewFirst : α × σ₁ → View n E Value) (viewSecond : α × σ₂ → View n E Value)
    (handles : Value × RegistrationNativeLedger.State → Handle → Prop)
    (observe : View n E Value → Bool) (reads : ReadsSlotPresence handles observe)
    (views : ∀ result₁ result₂, result₁.1 = result₂.1 → related result₁.2 result₂.2 → ¬ badFirst result₁.2 →
      (viewFirst result₁).result.map (fun finished => finished.2.1) =
        (viewSecond result₂).result.map (fun finished => finished.2.1) ∧
      (∀ inner, (viewFirst result₁).result.map (fun finished => finished.2.1) = some inner →
        ∀ handle, handles inner handle →
          (((viewFirst result₁).slots handle).isSome ↔ ((viewSecond result₂).slots handle).isSome))) :
    ENNReal.ofReal (discreteDistance
      ((fun result => observe (viewFirst result)) <$> (simulateQ first work).run before₁)
      ((fun result => observe (viewSecond result)) <$> (simulateQ second work).run before₂)) ≤
      Pr{let result ← (simulateQ first work).run before₁}[badFirst result.2] := by
  classical
  apply distance_of_until_bad ((simulateQ first work).run before₁) ((simulateQ second work).run before₂)
    (fun result => observe (viewFirst result)) (fun result => observe (viewSecond result))
    (fun result => badFirst result.2) (fun result => badSecond result.2)
  apply relTriple_post_mono (PqxdhServerAuthEntryFactor.relTriple_until_bad first second related badFirst badSecond
    keepsFirst keepsSecond step work before₁ before₂ (Or.inl start))
  intro result₁ result₂ paired
  rcases paired with ⟨same, linked⟩ | bothBad
  · by_cases bad : badFirst result₁.2
    · exact Or.inr ⟨bad, (flags _ _ linked).mp bad⟩
    · have data := views result₁ result₂ same linked bad
      exact Or.inl ⟨reads _ _ data.1 data.2, flags _ _ linked⟩
  · exact Or.inr bothBad

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ReadsSlotPresence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ReadsSlotPresence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ReadsSlotPresence excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lr_reads_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lr_reads_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lr_reads_slots includes [BeaconcryptCore.Computational.RegistrationNativeLorRecordSecurity.recordObserver]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_reads_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_reads_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_reads_slots includes [BeaconcryptCore.Computational.RegistrationNativeCanonicalSelector.selected]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.distance_of_until_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.distance_of_until_bad

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.distance_of_until_bad includes [OracleComp.ProgramLogic.Relational.prEvent_le_of_relTriple]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.simulated_slot_observer_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.simulated_slot_observer_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.simulated_slot_observer_bound includes [BeaconcryptCore.Computational.PqxdhServerAuthEntryFactor.relTriple_until_bad]

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type}
variable {ι : Type} {base : OracleSpec ι}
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


local notation "size" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- On an actual eligible ghost view, all LR-admitted test handles have ghost slots. The original wrapper supplies the cached test required by accepted ghost coverage. -/
theorem ghost_lr_tests_present
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (filter : RegistrationNativeLorEvents.Filter (Value × Out))
    (target : Fin budget.accept × Fin budget.capacity)
    (view : RegistrationNativeRecordPackage.View size (EA size source KemSK P) (Value × Out))
    (member : view ∈ support (ghostReal setup codecD routeD
      (ghostWork (n := size) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × EA size source KemSK P)
    (found : view.result = some finished)
    (eligible : RegistrationNativeLorCanonical.j setup.source.crypto canonical serverKeyId budget filter target finished.2.1 = true) :
    RegistrationNativeLorCanonical.OnTests setup.source.crypto canonical serverKeyId finished.2.1.2.ledger.transcript
      (fun handle => (view.slots handle).isSome) := by
  classical
  let guess : Value × Out → Bool := fun _ => false
  obtain ⟨real, represented, r, reached, outcome⟩ := ghost_support configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codecD routeD target view member
  have cached : finished.2.1.2.ledger.test.isSome = true := by
    cases original : real.result with
    | none => simp only [represented, ghostView, original, eraseOutcome, Option.map_none, reduceCtorEq] at found
    | some originalResult =>
      have raw : some originalResult ∈ support (ghostWork (n := size) (KemSK := KemSK) configuration bounds first second budget
          previous ensureInit identityIndex serverKeyId target) := by
        have projected : r.1 ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codecD routeD)
            (ghostWork (n := size) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
              identityIndex serverKeyId target)).run' PqxdhRecordLiftWorld.initial) := by
          rw [StateT.run'_eq, support_map]
          exact ⟨r, reached, rfl⟩
        have supported := OracleComp.support_simulateQ_run'_subset _ _ _ projected
        simpa only [outcome, original] using supported
      have erased : some (originalResult.1, originalResult.2.1, originalResult.2.2.1) = some finished := by
        simpa only [represented, ghostView, original, eraseOutcome, Option.map_some] using found
      have same : originalResult.2.1 = finished.2.1 := congrArg (fun result => result.2.1) (Option.some.inj erased)
      have originalEligible : RegistrationNativeLorCanonical.j setup.source.crypto canonical serverKeyId budget filter target originalResult.2.1 = true := by
        simpa only [same] using eligible
      simpa only [same] using ghost_eligible_test_cached configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target originalResult raw filter
          (by simpa only [RegistrationNativePlatformConcreteSource.wire] using originalEligible)
  have hit : RegistrationNativeSelectedRecordTrace.viewSelected
      (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target false) view = true := by
    simp only [RegistrationNativeSelectedRecordTrace.viewSelected, RegistrationNativeSelectedRecordTrace.outcomeSelected,
      found, Option.elim_some, RegistrationNativeLorRecordSecurity.observer, Bool.false_eq_true, reduceIte,
      eligible, cached, Bool.and_self]
  obtain ⟨selected, selectedMember, hidden⟩ := ghost_cover_of_bridge configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId filter guess bounded target false
    (bridge_holds configuration bounds first second budget previous ensureInit identityIndex serverKeyId filter guess target false)
    view member hit
  have same : finished = selected := Option.some.inj (found.symm.trans (Option.mem_def.mp selectedMember))
  simpa only [← same] using hidden

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_lr_tests_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_lr_tests_present

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_lr_tests_present includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_cover_of_bridge,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_eligible_test_cached]
