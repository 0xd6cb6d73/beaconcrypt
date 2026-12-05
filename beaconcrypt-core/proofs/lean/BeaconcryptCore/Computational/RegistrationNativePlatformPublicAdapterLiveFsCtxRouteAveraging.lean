-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteEvent

/-! Literal startup-first probed native events and exact same-prefix event averaging. The final generic transfer keeps World, all protected roots/lineages, candidates and selected key, with only the approved pure SpanFits condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth
/-- Event-only averaging over the SAME arbitrary actual prefix. The local per-value equality is proof algebra, not a final protocol premise. -/
private theorem bool_bind_true_congr {Input : Type} (sampled : ProbComp Input)
    (left right : Input → ProbComp Bool)
    (same : ∀ value ∈ support sampled,
      Pr{let bit ← left value}[bit = true] = Pr{let bit ← right value}[bit = true]) :
    Pr{let bit ← sampled >>= left}[bit = true] = Pr{let bit ← sampled >>= right}[bit = true] := by
  change prEvent ((fun bit => bit = true) <$> (sampled >>= left)) =
    prEvent ((fun bit => bit = true) <$> (sampled >>= right))
  simp only [map_bind]
  exact OracleComp.prEvent_bind_congr_of_support sampled _ _ same

/-- Native Boolean data algebra only: actual startup failure stays false; independent unused World draws may be discarded. No CTX/source-state conclusion is inferred here. -/
theorem native_world_order {Input Prepared : Type}
    (startup : ProbComp Input) (prepare : Input → Option (ProbComp Prepared))
    (sample : ProbComp CellService.World)
    (body : Input → Prepared → CellService.World → ProbComp Bool) :
    EvalDistEq
      (do let world ← sample
          let actual ← startup
          match prepare actual with
          | none => pure false
          | some preparation => do
            let prepared ← preparation
            body actual prepared world)
      (do let actual ← startup
          match prepare actual with
          | none => pure false
          | some preparation => do
            let prepared ← preparation
            let world ← sample
            body actual prepared world) := by
  apply (EvalDistEq.bind_bind_swap sample startup (fun world actual =>
    match prepare actual with
    | none => pure false
    | some preparation => do
      let prepared ← preparation
      body actual prepared world)).trans
  apply EvalDistEq.bind_right
  intro actual
  cases selected : prepare actual with
  | none => exact EvalDistEq.bind_const sample (pure false)
  | some preparation =>
    exact EvalDistEq.bind_bind_swap sample preparation (fun world prepared => body actual prepared world)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A J U : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (rootIndex : Nat) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (direction : Direction) (depth : Nat)
variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : RegistrationNativeExperiment.Public → A × U → Bool)
variable (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)
variable (discipline : ∀ publication, SlotClient (upper publication) core refused (ok publication) (cands publication))
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))


/-- The literal original startup-first probed game for any publication-dependent upper client. The original UNSTOPPED work is retained; only stopFrom controls the original cell service. All full native returned states remain until the original event projection. -/
noncomputable def atDepthOf
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) : ProbComp Bool := do
  let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
  match actual.val.1.ready with
  | none => pure false
  | some ready => do
    let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
    let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared
    CellService.game setup.source (CellService.cells (fun other => if other = direction then depth + 1 else 1)) CellService.coins
      (CellService.targetProbe (fun result => tpos ready.initial.public result.1)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
          ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run (upperBefore ready.initial.public))).run
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
            (RegistrationNativeKemServerState.project ready.initial.state, previous))))
      (stopFrom direction depth)
      (CellService.okTarget (fun result => ok ready.initial.public result.1 &&
        decide (tpos ready.initial.public result.1 = some (direction, depth)))
        (fun result => cands ready.initial.public result.1))
      (fun other probed => spans ready.initial.public other probed.1.1)
      (fun probed => cands ready.initial.public probed.1.1)

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH

/-- The exact targetProbe_game factorization and native-only independent-draw reorder preserve the ORIGINAL Boolean event, including the selected-key gate and startup None. -/
theorem atDepthOf_world
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) :
    EvalDistEq
      (atDepthOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
        direction depth ok cands spans tpos)
      (do let world ← CellService.cells (fun other => if other = direction then depth + 1 else 1)
          StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
            (direction := direction) (ordinal := depth) spans tpos <$>
            Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
              upper work upperBefore world (stopFrom direction depth)) := by
  have order := native_world_order
    (Startup.packet (n := n) configuration identityIndex identifier rng previous)
    (fun actual => actual.val.1.ready.map (fun ready =>
      (fun prepared => (ready, prepared)) <$>
        RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2))
    (CellService.cells (fun other => if other = direction then depth + 1 else 1))
    (fun _ pair world =>
      let ready := pair.1
      let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
        configuration ready.initial.created ready.initial.credential target pair.2
      (fun result => CellService.eventK setup.source world
        (fun value => ok ready.initial.public value.1 &&
          decide (tpos ready.initial.public value.1 = some (direction, depth)))
        (fun other value => spans ready.initial.public other value.1)
        (fun value => cands ready.initial.public value.1)
        (fun value => tpos ready.initial.public value.1) result) <$>
        simulateQ (CellService.impl setup.source world (stopFrom direction depth) + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
            ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run (upperBefore ready.initial.public))).run
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
              (RegistrationNativeKemServerState.project ready.initial.state, previous))))
  apply EvalDistEq.symm
  convert order using 1
  · unfold Startup.native
    simp only [map_bind]
    congr 1
    funext world
    congr 1
    funext actual
    cases actual.val.1.ready with
    | none => simp only [map_pure, StartupWithholding.eventK, Option.map_none]
    | some ready =>
      simp only [Option.map_some, bind_map_left, map_bind, bind_pure_comp, Functor.map_map]
      rfl
  · unfold atDepthOf
    congr 1
    funext actual
    cases actual.val.1.ready with
    | none => rfl
    | some ready =>
      simp only [Option.map_some, bind_map_left]
      apply congrArg (fun next : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK → ProbComp Bool =>
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) >>= next)
      funext prepared
      simp only [CellService.game]
      apply congrArg (fun next : CellService.World → ProbComp Bool =>
        (CellService.cells (fun other => if other = direction then depth + 1 else 1)) >>= next)
      funext world
      exact CellService.targetProbe_world
        (Result := (A × U) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
        setup.source world (stopFrom direction depth) CellService.coins
        (fun result => tpos ready.initial.public result.1) _
        (fun result => ok ready.initial.public result.1 &&
          decide (tpos ready.initial.public result.1 = some (direction, depth)))
        (fun other result => spans ready.initial.public other result.1)
        (fun result => cands ready.initial.public result.1)


include objects ensureInit serverEd discipline in
/-- Exact generic target-cell event transfer at the fixed Envelope decoder. SpanFits is the approved PURE generic event condition and is discharged by each concrete endpoint. All roots, BOTH lineages, target position, candidates and SAME selected-key conjunct remain. -/
theorem ctx_route_unfiltered_of
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat))
    (fits : ∀ publication, SpanFits (ok publication) (spans publication) direction depth) :
    Pr{let bit ← (atDepthOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth ok cands spans tpos)}[bit = true] =
    Pr{let result ← (jointUOf ctxDecode setup.source.crypto
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction depth))}[
      (decisionOf setup.source ok spans cands tpos direction depth result.2.1 &&
        !decide (result.1 ∈ candsOf cands result.2.1)) = true] := by
  classical
  have factor := atDepthOf_world (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore direction depth ok cands spans tpos
  have averaged := bool_bind_true_congr
    (CellService.cells (fun other => if other = direction then depth + 1 else 1))
    (fun world => StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands)
      (world := world) (direction := direction) (ordinal := depth) spans tpos <$>
      Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore world (stopFrom direction depth))
    (fun world => (fun result => StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands)
      (world := world) (direction := direction) (ordinal := depth) spans tpos result.1) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto
        (CellService.keyAt setup.source world (direction, depth)))
        (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
          upper work upperBefore world (stopFrom direction depth) direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
    (by
      intro world _
      simpa only [prEvent_map] using withhold_world_of (n := n)
        (configuration := configuration) (target := target) (rootIndex := rootIndex)
        (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
        (upper := upper) (work := work) (upperBefore := upperBefore) (world := world)
        (direction := direction) (depth := depth) (core := core) (refused := refused)
        (ok := ok) (cands := cands) (discipline := discipline) (views := views)
        (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) spans tpos)
  have keyed := (key_route_of (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore direction depth).prEvent_eq
    (fun result => (decisionOf setup.source ok spans cands tpos direction depth result.2 &&
      !decide (result.1 ∈ candsOf cands result.2)) = true)
  apply (factor.prEvent_eq (fun bit => bit = true)).trans
  apply averaged.trans
  simp only [map_bind, Functor.map_map] at keyed ⊢
  simp_rw [eventK_truncate setup _ ok spans cands tpos direction depth fits]
  exact keyed

#guard_full_output_values atDepthOf includes [Startup.packet, RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare, RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH, CellService.targetProbe]
#guard_full_output_values atDepthOf excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered, RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component]
#guard_full_output_values atDepthOf_world includes [CellService.targetProbe_world, native_world_order]
#guard_full_output_values ctx_route_unfiltered_of includes [withhold_world_of, eventK_truncate, key_route_of]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.atDepthOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.atDepthOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.native_world_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.native_world_order
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.atDepthOf_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.atDepthOf_world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_unfiltered_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_unfiltered_of

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
