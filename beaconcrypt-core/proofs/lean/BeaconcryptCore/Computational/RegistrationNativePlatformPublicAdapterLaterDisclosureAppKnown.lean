-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
/-! Known World for the APP observer (A-FA-17a).

This module is the APP counterpart of `known_world` (A-FA-17). It relates the APP entry game `LaterDisclosureKeyStage.appEntryGame` to the APP record view `LaterDisclosureSkeleton.appView` evaluated on the ghost record views `ghostReal` of the decorated known World client `ghostWork`, at the same concrete codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)` and route `RegistrationNativePlatformPublicAdapterRouting.route` as `known_world`.

* `app_known_world_false`: for the selector bit the two sides are equal in distribution. The selector view reads no slot, so the entry game is the known World run (`known_run`) read through the selector, which is the selector on the ghost record views (`ghost_selected`). No hypothesis is needed.
* `ghost_designated_present` (observer-free coverage): under the original public budget, on every supported ghost view, a handle designated to `(session, target.2)` on the final ledger whose session's first parsed Accept has the target ordinal holds a ghost slot. The proof follows the A-FA-17 peer and owner bridges per handle (`peer_half`, `owner_half` with the run bridges and the bundle alignment), then turns the atom install into a slot (`ghost_work_slot`); the size bound comes from the Build of the designated session (`designate_build`, `build_counted`, `wrap_build_cap`).
* `ghost_app_present` (APP coverage): if the selector picks `target`, the handle of the claimed fresh entry holds a ghost slot. The selector gives exactly the scan and designation that `ghost_designated_present` needs (`RegistrationNativeCanonicalSelector.choose_literal` on the consistent ledger).
* `app_known_world_true`: for the winning bit, the entry game's probability of `true` is at most that of the APP winning view on the ghost record views. A true decision implies the selector, so the winning view's fresh-hit conjunct only needs the slot bit that `ghost_app_present` supplies. Equality does not hold in general, because the winning view does not check the `Pinned` conjunct of the decision.

The only hypothesis is `bounded` (the same original-budget hypothesis as `known_world` and `LaterDisclosureKeyStage.app_key_hop`), and only the winning bit and the coverage facts use it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSelectedRecordTrace (outcomeSelected viewSelected)

/-! ## Transcript facts -/

section Generic

/-- On a consistent ledger with at most `budget.cap 4` build entries, any designation names a successful Build, so the budget allows at least one Build and the ghost size covers `1 + budget.cap 5`. -/
private theorem designated_room {Reader Response : Type} (budget : PqxdhDeploymentInterface.Budget)
    (state : RegistrationNativeLedger.State) (consistent : RegistrationNativeLedger.Consistent state)
    (capped : RegistrationNativeParsedTargetCaps.classCount 4 state.transcript ≤ budget.cap 4)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (handle : PqxdhDeploymentInterface.Handle) (target : Nat × Nat)
    (designated : PqxdhDeploymentTranscript.designate crypto codec serverKid state.ledger.transcript handle = some target) :
    1 + budget.cap 5 ≤ budget.cap 4 + budget.cap 5 := by
  obtain ⟨payload, response, member⟩ := designate_build crypto codec serverKid _ handle target designated
  have same : state.ledger.transcript = state.transcript.map RegistrationNativeInterface.Entry.erase := consistent
  rw [same] at member
  have counted := (build_counted _ _ _ _ member).trans capped
  omega

/-- On a consistent ledger, a true selector at `target` with claimed fresh entry `entry` gives a session whose first parsed Accept has ordinal `target.1` and to which `entry.handle` is designated with owner `target.2`. -/
private theorem selected_scan {Value : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKeyId : U64) (budget : PqxdhDeploymentInterface.Budget) (claim : Value → Option (Nat × Pqxdh.Bytes))
    (target : RegistrationNativeCanonicalSelector.Target budget) (value : Value) (ledger : RegistrationNativeLedger.State)
    (consistent : RegistrationNativeLedger.Consistent ledger)
    (chosen : RegistrationNativeCanonicalSelector.selected crypto wire serverKeyId budget claim target value ledger = true)
    (index : Nat) (guess : Pqxdh.Bytes) (entry : PqxdhDeploymentSecrecy.FreshEntry)
    (claimed : claim value = some (index, guess)) (fresh : ledger.ledger.fresh[index]? = some entry) :
    ∃ session raw, RegistrationNativePublicObservation.firstAccept wire session
        (ledger.transcript.map RegistrationNativeLedgerHiding.view) = some (target.1.val, raw) ∧
      PqxdhDeploymentTranscript.designate crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId
        ledger.ledger.transcript entry.handle = some (session, target.2.val) := by
  have picked : RegistrationNativeCanonicalSelector.chooseLedger crypto wire serverKeyId budget ((claim value).map Prod.fst)
      ledger = some target := of_decide_eq_true chosen
  rw [RegistrationNativeCanonicalSelector.choose_literal crypto wire serverKeyId budget _ ledger consistent, claimed] at picked
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_eq_some_iff] at picked
  obtain ⟨claimedIndex, sameIndex, claimedEntry, located, selection, designated, first, scanned, final⟩ := picked
  obtain rfl := Option.some.inj sameIndex
  rw [fresh] at located
  obtain rfl := Option.some.inj located
  split at final
  · simp only [Option.some.injEq] at final
    subst final
    exact ⟨selection.1.val, first.2, scanned,
      RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some crypto _ serverKeyId budget _ entry.handle
        selection designated⟩
  · cases final

end Generic

/-! ## Coverage and the two bits -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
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
variable (identityIndex : Nat) (serverKeyId : U64)
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "codecD" => CborRawCanonicalBuild.canonical
  (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Support transport for a finished ghost view: its outcome and the install log come from a supported guarded World run of the decorated client, the outcome with its log is a supported outcome of the decorated client, and the slot map is `ghostSlots` of the final environment state and log. -/
private theorem view_supported (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (view : RegistrationNativeRecordPackage.View cap (EA cap source KemSK P) (Value × Out))
    (member : view ∈ support (ghostReal setup codecD routeD
      (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
        serverKeyId target)))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × EA cap source KemSK P)
    (result : view.result = some finished) :
    ∃ log : Log cap, ∃ r ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codecD routeD)
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
          serverKeyId target)).run PqxdhRecordLiftWorld.initial),
      r.1 = some (finished.1, finished.2.1, (finished.2.2, log)) ∧
      some (finished.1, finished.2.1, (finished.2.2, log)) ∈ support (ghostWork (n := cap) (KemSK := KemSK) configuration
        bounds first second budget previous (pure true) identityIndex serverKeyId target) ∧
      view.slots = ghostSlots finished.2.2 log := by
  obtain ⟨real, rfl, r, reached, found⟩ := ghost_support configuration bounds first second budget previous (pure true)
    identityIndex serverKeyId codecD routeD target view member
  obtain ⟨outcome, produced, rawView, slots⟩ := real
  cases outcome with
  | none =>
    simp only [ghostView, eraseOutcome, Option.map_none, reduceCtorEq] at result
  | some outcome =>
    obtain ⟨born, inner, a, log⟩ := outcome
    have same : some (born, inner, a) = some finished := result
    obtain rfl := Option.some.inj same
    refine ⟨log, r, reached, found, ?_, rfl⟩
    have projected : r.1 ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codecD routeD)
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
          serverKeyId target)).run' PqxdhRecordLiftWorld.initial) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨r, reached, rfl⟩
    have bare := support_simulateQ_run'_subset _ _ _ projected
    have found' : r.1 = some (born, inner, (a, log)) := found
    rw [found'] at bare
    exact bare

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Under the original public budget, the ledger of a supported decorated outcome is consistent and has at most `budget.cap 4` build entries (`ghost_ledger` and `wrap_build_cap`; no observer is involved). -/
private theorem ghost_consistent
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA cap source KemSK P × Log cap))
    (supported : some finished ∈ support (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget
      previous (pure true) identityIndex serverKeyId target)) :
    RegistrationNativeLedger.Consistent finished.2.1.2 ∧
      RegistrationNativeParsedTargetCaps.classCount 4 finished.2.1.2.transcript ≤ budget.cap 4 := by
  obtain ⟨initial, wrapped⟩ := ghost_ledger configuration bounds first second budget previous (pure true) identityIndex
    serverKeyId target finished supported
  exact wrap_build_cap _ _ _ bounds budget (first initial.public) (bounded initial.public) _ wrapped

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- **Observer-free coverage.** Under the original public budget, on every supported ghost record view, a handle designated to `(session, target.2)` on the final ledger transcript, whose session's first parsed Accept has ordinal `target.1`, holds a ghost slot. Peer handles go through `peer_half` and owner handles through `owner_half` (the A-FA-17 bridges, without the LR observer); `ghost_work_slot` turns the atom install into a slot. -/
theorem ghost_designated_present
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication)) :
    ∀ (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
      (view : RegistrationNativeRecordPackage.View cap (EA cap source KemSK P) (Value × Out)),
      view ∈ support (ghostReal setup codecD routeD
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
          serverKeyId target)) →
      ∀ finished, view.result = some finished →
        ∀ (session : Nat) (raw : Pqxdh.Bytes) (handle : PqxdhDeploymentInterface.Handle),
          RegistrationNativePublicObservation.firstAccept canonical session
              (finished.2.1.2.transcript.map RegistrationNativeLedgerHiding.view) = some (target.1.val, raw) →
          PqxdhDeploymentTranscript.designate setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) serverKeyId
              finished.2.1.2.ledger.transcript handle = some (session, target.2.val) →
          (view.slots handle).isSome = true := by
  intro target view member finished result session raw handle scanned designated
  obtain ⟨log, r, reached, found, supported, slots⟩ := view_supported configuration bounds first second budget previous
    identityIndex serverKeyId target view member finished result
  obtain ⟨born, inner, a⟩ := finished
  obtain ⟨consistent, capped⟩ := ghost_consistent configuration bounds first second budget previous identityIndex
    serverKeyId bounded target (born, inner, (a, log)) supported
  have room := designated_room budget inner.2 consistent capped _ _ _ handle _ designated
  have ledger : inner.2.ledger.transcript = inner.2.transcript.map RegistrationNativeInterface.Entry.erase := consistent
  have scanned' : RegistrationNativePublicObservation.firstAccept canonical session
      (inner.2.transcript.map RegistrationNativeLedgerHiding.view) = some (target.1.val, raw) := scanned
  have designated' : PqxdhDeploymentTranscript.designate setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical)
      serverKeyId inner.2.ledger.transcript handle = some (session, target.2.val) := designated
  rw [ledger] at designated'
  have reached' : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) routeD)
      (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
        serverKeyId target)).run PqxdhRecordLiftWorld.initial) := reached
  have found' : r.1 = some (born, inner, (a, log)) := found
  obtain ⟨install, located, logged, atom⟩ : ∃ install,
      log.find? (fun install => decide (install.handle = handle)) = some install ∧ install ∈ log ∧
        install.key.word = .atom := by
    cases handle with
    | peer keyId =>
      obtain ⟨-, prepared, -, drawn, token, birth⟩ := ghost_token_birth_bridge configuration bounds first second budget
        previous (pure true) identityIndex serverKeyId (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
        routeD target PqxdhRecordLiftWorld.initial r reached' (born, inner, (a, log)) found'
      obtain ⟨w, peer⟩ := ghost_peer_bridge configuration bounds first second budget previous (pure true) identityIndex
        serverKeyId (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) routeD target
        PqxdhRecordLiftWorld.initial r reached' (born, inner, (a, log)) found'
      exact peer_half target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify inner.2.transcript
        a.entry log w token peer serverKeyId session target.2.val raw scanned' keyId designated'
        (birth_aligned_target budget.create target.2 prepared drawn inner.2.transcript a.entry birth)
    | owner index =>
      obtain ⟨-, prepared, -, drawn, -, birth, bridge, built, atom⟩ := ghost_owner_joint configuration bounds first second
        budget previous (pure true) identityIndex serverKeyId
        (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) routeD target PqxdhRecordLiftWorld.initial r
        reached' (born, inner, (a, log)) found'
      exact owner_half target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify inner.2.transcript
        a.entry log target.2.val bridge built atom serverKeyId session raw scanned' index designated'
        (birth_aligned_target budget.create target.2 prepared drawn inner.2.transcript a.entry birth)
  obtain ⟨slot, slotted, -⟩ := ghost_work_slot (n := cap) configuration bounds first second budget previous (pure true)
    identityIndex serverKeyId bounded target (some (born, inner, (a, log))) supported born inner (a, log) rfl install logged
    atom room
  have slotted' : slotOf true a.entry install.key = some slot := slotted
  rw [slots]
  show (ghostSlots a log handle).isSome = true
  simp only [ghostSlots, located, slotted', Option.isSome_some]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- **APP coverage** (the handle set of A-FA-19's `app_reads_slots`). Under the original public budget, on every supported ghost record view, if the selector picks `target`, the handle of the claimed fresh entry holds a ghost slot. -/
theorem ghost_app_present
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication)) :
    ∀ (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
      (view : RegistrationNativeRecordPackage.View cap (EA cap source KemSK P) (Value × Out)),
      view ∈ support (ghostReal setup codecD routeD
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
          serverKeyId target)) →
      ∀ finished, view.result = some finished →
        RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
            finished.2.1.1 finished.2.1.2 = true →
        ∀ (index : Nat) (guess : Pqxdh.Bytes) (entry : PqxdhDeploymentSecrecy.FreshEntry),
          claim finished.2.1.1 = some (index, guess) →
          finished.2.1.2.ledger.fresh[index]? = some entry →
          (view.slots entry.handle).isSome = true := by
  intro target view member finished result chosen index guess entry claimed fresh
  obtain ⟨log, -, -, -, supported, -⟩ := view_supported configuration bounds first second budget previous identityIndex
    serverKeyId target view member finished result
  obtain ⟨consistent, -⟩ := ghost_consistent configuration bounds first second budget previous identityIndex serverKeyId
    bounded target (finished.1, finished.2.1, (finished.2.2, log)) supported
  obtain ⟨session, raw, scanned, designated⟩ := selected_scan setup.source.crypto canonical serverKeyId budget claim target
    finished.2.1.1 finished.2.1.2 consistent chosen index guess entry claimed fresh
  exact ghost_designated_present configuration bounds first second budget previous identityIndex serverKeyId bounded target
    view member finished result session raw entry.handle scanned designated

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- **`app_known_world_false` (A-FA-17a).** The APP selector entry game equals in distribution the APP selector view on the ghost record views. The selector reads no slot, so no coverage and no budget hypothesis is needed. -/
theorem app_known_world_false :
    ∀ target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget,
      RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appEntryGame configuration identityIndex serverKeyId bounds
          first second budget previous claim target false =ᵈ
        RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target false <$>
          ghostReal setup codecD routeD
            (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
              serverKeyId target) := by
  intro target
  have game : RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appEntryGame configuration identityIndex
      serverKeyId bounds first second budget previous claim target false =
      (fun r => outcomeSelected (fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical
          serverKeyId budget claim target result.1 result.2) r.1) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
          (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) routeD)
          (knownWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
            serverKeyId target)).run PqxdhRecordLiftWorld.initial :=
    known_run (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId
      (fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2) target
  have selected := ghost_selected (n := cap) configuration bounds first second budget previous (pure true) identityIndex
    serverKeyId codecD routeD (fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical
      serverKeyId budget claim target result.1 result.2) target
  rw [game.trans selected.symm]
  exact EvalDistEq.refl _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Pointwise step of the winning bit: on a supported ghost view, a true APP decision implies the APP winning view. The decision gives the claim, the fresh entry, its message and the selector; `ghost_app_present` gives the slot bit. -/
private theorem app_decision_winning
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (view : RegistrationNativeRecordPackage.View cap (EA cap source KemSK P) (Value × Out))
    (member : view ∈ support (ghostReal setup codecD routeD
      (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
        serverKeyId target)))
    (hit : viewSelected (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim
      target) view = true) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target true view =
      true := by
  rcases result : view.result with _ | finished
  · simp only [viewSelected, outcomeSelected, result, Option.elim_none, Bool.false_eq_true] at hit
  · have decided : RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
        finished.2.1 = true := by
      simpa only [viewSelected, outcomeSelected, result, Option.elim_some] using hit
    simp only [RegistrationNativeCanonicalCoverage.decision, RegistrationNativeCanonicalCoverage.event,
      RegistrationNativeCanonicalCoverage.GoodSelectedAt, decide_eq_true_eq] at decided
    obtain ⟨⟨index, guess, entry, -, claimed, fresh, -, -, guessed, -⟩, chosen⟩ := decided
    have slot := ghost_app_present configuration bounds first second budget previous identityIndex serverKeyId claim bounded
      target view member finished result chosen index guess entry claimed fresh
    show RegistrationNativeWeightedRecordView.winning setup.source.crypto canonical serverKeyId budget claim target view = true
    simp only [RegistrationNativeWeightedRecordView.winning, RegistrationNativeWeightedRecordView.selection, viewSelected,
      outcomeSelected, result, Option.elim_some, RegistrationNativeRecordViewFresh.event, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨chosen, finished, Option.mem_def.mpr result, index, guess, entry, claimed, fresh, slot, guessed⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- **`app_known_world_true` (A-FA-17a, inequality form).** Under the original public budget, the probability that the APP winning entry game outputs `true` is at most the probability that the APP winning view is true on the ghost record views. This is the direction A-FA-21b needs; equality fails in general because the winning view does not check the decision's `Pinned` conjunct. -/
theorem app_known_world_true
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication)) :
    ∀ target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget,
      𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appEntryGame configuration identityIndex serverKeyId
          bounds first second budget previous claim target true] {true} ≤
        𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target true <$>
          ghostReal setup codecD routeD
            (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
              serverKeyId target)] {true} := by
  intro target
  have game : RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appEntryGame configuration identityIndex
      serverKeyId bounds first second budget previous claim target true =
      (fun r => outcomeSelected (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget
          claim target) r.1) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
          (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) routeD)
          (knownWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
            serverKeyId target)).run PqxdhRecordLiftWorld.initial :=
    known_run (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId
      (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target) target
  have selected := ghost_selected (n := cap) configuration bounds first second budget previous (pure true) identityIndex
    serverKeyId codecD routeD
    (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target) target
  rw [game.trans selected.symm, ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  refine ((prEvent_map _ _ (fun b => b = true)).trans_le ?_).trans_eq (prEvent_map _ _ (fun b => b = true)).symm
  exact prEvent_mono_of_support _ _ _ fun view member hit =>
    app_decision_winning configuration bounds first second budget previous identityIndex serverKeyId claim bounded target
      view member hit

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_designated_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_designated_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_app_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_app_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.app_known_world_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.app_known_world_false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.app_known_world_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.app_known_world_true
