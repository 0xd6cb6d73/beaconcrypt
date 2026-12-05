-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownWhole
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownCountRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownTrace
/-! Known World composition (A-FA-17 step K).

The LR entry game `LaterDisclosureKeyStage.lorEntryGame` equals in distribution the record observer `RegistrationNativeLorRecordSecurity.recordObserver` evaluated on the ghost record views `ghostReal` of the decorated known World client `ghostWork`, at the concrete codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)` and route `RegistrationNativePlatformPublicAdapterRouting.route` (decisions D3, D5, D9 of the A-FA-17 plan).

The chain has three links.
1. `WK.Whole.known_run`: the entry game is the native observer on the outcome of the known World run.
2. Record-view naturality (`real_map`, `real_erase`, `ghost_selected`): the outcome coordinate of the ghost record views is the known World run outcome. The support transport `ghost_support` maps every ghost view to a World-run outcome of `ghostWork`.
3. Coverage (`ghost_cover_of_bridge`): on every supported ghost view with a true native observer, every admitted test handle holds a ghost slot (`TestsHidden`). It combines the trace bridge (`BridgeTarget`, the step V2 §5 statement on World-run support, discharged by step V3) with V1 (`ghost_work_slot`) and V2 (`ghost_build_cap`). `cover_probability` then turns the record observer into the native observer.

`known_world_of_bridge` is the composed statement. It is conditional on `BridgeTarget`; step V3 proves the bridge (`bridge_holds`, WK.BridgeFinal), and the endpoint `known_world` in the top module `RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown` is its instance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativeRecordPackage (View)
open RegistrationNativeSelectedRecordTrace (outcomeSelected viewSelected)

/-! ## Generic facts -/

section Generic
variable {n : Nat}

/-- A Boolean probabilistic computation is determined in distribution by its probability of `true`. -/
theorem bool_evalDistEq (p q : ProbComp Bool) (same : Pr{let x ← p}[x = true] = Pr{let x ← q}[x = true]) : p =ᵈ q := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]
  intro b
  cases b with
  | true => exact same
  | false =>
    have left := prEvent_not_eq_one_sub p (fun x => x = true)
    have right := prEvent_not_eq_one_sub q (fun x => x = true)
    simp only [Bool.not_eq_true] at left right
    rw [left, right, same]

/-- Monotonicity of the all-admitted-tests property. -/
theorem onTests_mono (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (transcript : List PqxdhDeploymentInterface.Entry) (property other : PqxdhDeploymentInterface.Handle → Prop)
    (held : RegistrationNativeLorCanonical.OnTests crypto wire serverKeyId transcript property)
    (implies : ∀ handle, property handle → other handle) :
    RegistrationNativeLorCanonical.OnTests crypto wire serverKeyId transcript other :=
  fun before entry after handle left right split query admitted =>
    implies handle (held before entry after handle left right split query admitted)

/-- Drop the install log from a decorated record view, keeping the actual slot map. -/
def eraseView {E L Value : Type} (view : View n (E × L) Value) : View n E Value :=
  ⟨eraseOutcome view.result, view.produced, view.raw, view.slots⟩

/-- Naturality of the real record view in the World client's outcome. -/
theorem real_map {ι KemSK Reader Response E₁ E₂ Value₁ Value₂ : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) (Outcome E₁ Value₁))
    (f : Outcome E₁ Value₁ → Outcome E₂ Value₂) :
    RegistrationNativeRecordViewCrypto.real setup codec route (f <$> work) =
      (fun view => (⟨f view.result, view.produced, view.raw, view.slots⟩ : View n E₂ Value₂)) <$>
        RegistrationNativeRecordViewCrypto.real setup codec route work := by
  rw [RegistrationNativeRecordViewCrypto.real_source, RegistrationNativeRecordViewCrypto.real_source]
  simp only [CborRawRecordOriginFlatten.interpret, simulateQ_map, StateT.run_map, Functor.map_map,
    RegistrationNativeRecordPackage.nativeView]

end Generic

/-! ## The ghost record views and the known World run -/

section Clients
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Ghost erasure lifted to record views (the naturality one-liner of steps G/V2): dropping the install log from the record views of the decorated client gives exactly the record views of the known World client. -/
theorem real_erase {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity) :
    eraseView <$> RegistrationNativeRecordViewCrypto.real setup codec route
        (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target) =
      RegistrationNativeRecordViewCrypto.real setup codec route
        (knownWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target) := by
  rw [← ghost_erase (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
    serverKeyId target, real_map]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The native selection on the ghost record views is the native selection on the outcome of the known World run under the guarded World. -/
theorem ghost_selected {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (event : (Value × Out) × RegistrationNativeLedger.State → Bool)
    (target : Fin budget.accept × Fin budget.capacity) :
    viewSelected event <$> ghostReal setup codec route
        (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target) =
      (fun r => outcomeSelected event r.1) <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (knownWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
            serverKeyId target)).run PqxdhRecordLiftWorld.initial := by
  calc viewSelected event <$> ghostReal setup codec route
        (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target)
      = (fun view : View n (EA n source KemSK P) (Value × Out) => outcomeSelected event view.result) <$>
          (eraseView <$> RegistrationNativeRecordViewCrypto.real setup codec route
            (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
              serverKeyId target)) := by
        rw [ghostReal, Functor.map_map, Functor.map_map]
        rfl
    _ = (fun view : View n (EA n source KemSK P) (Value × Out) => outcomeSelected event view.result) <$>
          RegistrationNativeRecordViewCrypto.real setup codec route
            (knownWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
              serverKeyId target) := by
        rw [real_erase configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route target]
    _ = outcomeSelected event <$> (View.result <$> RegistrationNativeRecordViewCrypto.real setup codec route
          (knownWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
            serverKeyId target)) := (Functor.map_map _ _ _).symm
    _ = _ := by
        rw [RegistrationNativeRecordViewCrypto.real_result_source, RegistrationNativeRecordPackage.actual, Functor.map_map]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Support transport: every ghost record view is the ghost view of a real record view whose outcome is the outcome of a supported guarded World run of the decorated client. -/
theorem ghost_support {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity)
    (view : View n (EA n source KemSK P) (Value × Out))
    (member : view ∈ support (ghostReal setup codec route
      (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
        serverKeyId target))) :
    ∃ real : View n (EA n source KemSK P × Log n) (Value × Out), view = ghostView real ∧
      ∃ r ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target)).run PqxdhRecordLiftWorld.initial), r.1 = real.result := by
  rw [ghostReal, support_map] at member
  obtain ⟨real, reached, rfl⟩ := member
  refine ⟨real, rfl, ?_⟩
  have result : real.result ∈ support (View.result <$> RegistrationNativeRecordViewCrypto.real setup codec route
      (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
        serverKeyId target)) := by
    rw [support_map]
    exact ⟨real, reached, rfl⟩
  rw [RegistrationNativeRecordViewCrypto.real_result_source, RegistrationNativeRecordPackage.actual, support_map] at result
  obtain ⟨r, supported, found⟩ := result
  exact ⟨r, supported, found⟩

/-- The step V3 target (STEP-V2 §5), verbatim up to notation: under the original public budget, on every supported guarded World run of the decorated known client at the D5 codec and route, a finished outcome with a true native LR observer has, for every admitted test handle, a most recent install log entry whose Key is an atom Key received in the final entry state. Discharged by step V3 (the Bridge run invariant); it is a lemma input, not an endpoint premise. -/
def BridgeTarget (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) : Prop :=
  (∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication)) →
    ∀ r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
        (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) RegistrationNativePlatformPublicAdapterRouting.route)
      (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
        target)).run PqxdhRecordLiftWorld.initial),
    ∀ finished, r.1 = some finished →
      RegistrationNativeLorRecordSecurity.observer setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
          budget filter guess target winning finished.2.1 = true →
        RegistrationNativeLorCanonical.OnTests setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
          finished.2.1.2.ledger.transcript (fun handle =>
            ∃ install, finished.2.2.2.find? (fun install => decide (install.handle = handle)) = some install ∧
              install.key.word = .atom ∧ install.key ∈ finished.2.2.1.entry.inFlight)

section Lor
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "codecD" => CborRawCanonicalBuild.canonical
  (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "observe" => RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Coverage given the step V3 bridge (STEP-V2 §6): on every supported ghost record view at the D5 codec and route whose native LR observer is true, every admitted test handle holds a ghost slot. -/
theorem ghost_cover_of_bridge
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool)
    (bridge : BridgeTarget (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
      serverKeyId filter guess target winning) :
    ∀ view ∈ support (ghostReal setup codecD routeD
      (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
        serverKeyId target)),
      viewSelected (observe target winning) view = true →
        RegistrationNativeLorRecordTrace.TestsHidden setup.source.crypto canonical serverKeyId view := by
  intro view member hit
  obtain ⟨real, rfl, r, reached, found⟩ := ghost_support configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codecD routeD target view member
  obtain ⟨result, produced, raw, slots⟩ := real
  cases result with
  | none =>
    simp only [ghostView, eraseOutcome, viewSelected, outcomeSelected, Option.map_none, Option.elim_none,
      Bool.false_eq_true] at hit
  | some finished =>
    obtain ⟨born, inner, a, log⟩ := finished
    have observed : observe target winning inner = true := hit
    have found' : r.1 = some (born, inner, (a, log)) := found
    have supported : some (born, inner, (a, log)) ∈ support (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first
        second budget previous ensureInit identityIndex serverKeyId target) := by
      have projected : r.1 ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codecD routeD)
          (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
            serverKeyId target)).run' PqxdhRecordLiftWorld.initial) := by
        rw [StateT.run'_eq, support_map]
        exact ⟨r, reached, rfl⟩
      rw [← found']
      exact support_simulateQ_run'_subset _ _ _ projected
    have room : 1 + budget.cap 5 ≤ cap := by
      have built := (ghost_build_cap configuration bounds first second budget previous ensureInit identityIndex serverKeyId
        bounded target setup.source.crypto canonical serverKeyId filter guess winning (born, inner, (a, log)) supported
        observed).2.2
      omega
    have bridged := bridge bounded r reached (born, inner, (a, log)) found' observed
    refine ⟨(born, inner, a), Option.mem_def.mpr rfl, ?_⟩
    refine onTests_mono _ _ _ _ _ _ bridged fun handle logged => ?_
    obtain ⟨install, located, atom, _⟩ := logged
    have located' : log.find? (fun install => decide (install.handle = handle)) = some install := located
    obtain ⟨slot, slotted, _⟩ := ghost_work_slot (n := cap) configuration bounds first second budget previous ensureInit
      identityIndex serverKeyId bounded target (some (born, inner, (a, log))) supported born inner (a, log) rfl install
      (List.mem_of_find?_eq_some located') atom room
    have slotted' : slotOf true a.entry install.key = some slot := slotted
    show (ghostSlots a log handle).isSome = true
    simp only [ghostSlots, located', slotted', Option.isSome_some]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Coverage in probability form (step V (3)): given the bridge, the record observer and the native observer have the same probability on the ghost record views. -/
theorem ghost_probability_of_bridge
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool)
    (bridge : BridgeTarget (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
      serverKeyId filter guess target winning) :
    Pr{let view ← (ghostReal setup codecD routeD
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target))}[RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId
            budget filter guess target winning view = true] =
      Pr{let view ← (ghostReal setup codecD routeD
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
          serverKeyId target))}[viewSelected (observe target winning) view = true] :=
  cover_probability _ _ _ _ _ _ _ _ _ (ghost_cover_of_bridge configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId filter guess bounded target winning bridge)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Relation to the skeleton's hidden side (`LaterDisclosureSkeleton.MiddleHyp`, notation `lrView` = `recordObserver setup.source.crypto canonical serverKeyId budget filter guess`): the known-world right side is `lrView target winning` on the ghost view of the real record view of `ghostWork`, i.e. `(lrView target winning ∘ ghostView) <$> RecordViewCrypto.real setup codec route (ghostWork … target)`. A-FA-19 compares it with `lrView target winning <$> RecordViewCrypto.real setup codec route (work target)` for the hidden client. -/
theorem ghost_lrView {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target
        winning <$> ghostReal setup codec route
          (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
            serverKeyId target) =
      (fun view => RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter
          guess target winning (ghostView view)) <$>
        RegistrationNativeRecordViewCrypto.real setup codec route
          (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
            serverKeyId target) := by
  rw [ghostReal, Functor.map_map]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- `known_world` given the step V3 bridge (A-FA-17). The left side is literally the LR entry game `LaterDisclosureKeyStage.lorEntryGame` (= `entryGame (n := budget.cap 4 + budget.cap 5) … (lift (observe target winning)) (pure true) …`), so A-FA-21 can use this statement by `exact`. The right side is the record observer on the ghost record views of the decorated known World client at the D5 codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)` and route `RegistrationNativePlatformPublicAdapterRouting.route` (decision D3; see `ghost_lrView` for the skeleton form). The only hypotheses are `bounded` (decision D9, already a premise of `LaterDisclosureKeyStage.lor_key_hop`) and `bridge`, the step V3 target `BridgeTarget`; the premise-free `known_world` is `known_world_of_bridge … bounded target winning (V3 bridge theorem … bounded target winning)`. -/
theorem known_world_of_bridge
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) (winning : Bool)
    (bridge : BridgeTarget (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true)
      identityIndex serverKeyId filter guess target winning) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorEntryGame configuration identityIndex serverKeyId bounds
        first second budget previous filter guess target winning =ᵈ
      RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target
          winning <$> ghostReal setup codecD routeD
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
          serverKeyId target) := by
  have game : RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorEntryGame configuration identityIndex
      serverKeyId bounds first second budget previous filter guess target winning =
      (fun r => outcomeSelected (observe target winning) r.1) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
          (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) routeD)
          (knownWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
            serverKeyId target)).run PqxdhRecordLiftWorld.initial :=
    known_run (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId
      (observe target winning) target
  have selected := ghost_selected (n := cap) configuration bounds first second budget previous (pure true) identityIndex
    serverKeyId codecD routeD (observe target winning) target
  rw [game.trans selected.symm]
  refine bool_evalDistEq _ _ ((prEvent_map _ _ (fun b => b = true)).trans
    (Eq.trans ?_ (prEvent_map _ _ (fun b => b = true)).symm))
  exact (ghost_probability_of_bridge configuration bounds first second budget previous (pure true) identityIndex serverKeyId
    filter guess bounded target winning bridge).symm

end Lor

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bool_evalDistEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bool_evalDistEq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.onTests_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.onTests_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.real_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.real_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.real_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.real_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BridgeTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BridgeTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_cover_of_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_cover_of_bridge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_probability_of_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_probability_of_bridge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_lrView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_lrView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_world_of_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_world_of_bridge
