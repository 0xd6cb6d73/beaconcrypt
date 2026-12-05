-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRouteSlot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound

/-! The initial cell part is routed to the CTX game at the first Server-to-Beacon cell. The literal initial game, with one eager cell per direction and the initial stop, is exactly the generic probed atDepth game of the canonical initial client at that cell. The accepted generic route then gives the exact unfiltered CTX event with the target-key conjunct retained, the source-key law, the exact checked CTX event, and the nonce-stop gap bounded by the closed-form nonce loss. The CTX decoder is the fixed slot-opening decoder. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute (ctxRunOf jointUOf decisionOf candsOf atDepthOf truncate
  ctx_route_unfiltered_of key_route_of)
open RegistrationNativePlatformPublicAdapterLiveFsNonceBound (nonceLossOf nonce_gap_of nonce_flag_of)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom stopAt stopFrom_zero)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG initialClientGI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHop (initialCellPart)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth

/-- The one CTX decoder of the initial route: the fixed slot-opening payload decoder of the live route. -/
noncomputable abbrev ctxDecode : AdaptiveCtxReceive.RawDecoder :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.ctxDecode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.ctxDecode

/-- The canonical initial client as the generic upper client layer, at the actual Word observation decoder and the refused selected creation index. -/
noncomputable def initialUpper {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget) (bit : Bool) :
    RegistrationNativeExperiment.Public →
      QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK))
        (StateT (StateGI CellService.Handle source KemSK)
          (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))) :=
  fun _ => initialG last (some target.2.val) bit
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialUpper

/-- The initial CTX decision on the projected result: the original initial decision and the world byte gate on the root and both first-cell halves, with the target-key conjunct removed. False on a failed startup and after the sticky flag. -/
noncomputable def initialCtxDecision {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) {budget : PqxdhDeploymentInterface.Budget}
    (guess : RegistrationNativeExperiment.Public → Value → Bool) (target : Session budget) (bit : Bool)
    (_index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    Option ((RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World) → Bool :=
  decisionOf fixed (fun publication => initialOk fixed budget target winning (guess publication) bit)
    (fun _ _ _ => 1) (fun _ => initialCandsU) (fun _ _ => some (.serverToBeacon, 0)) .serverToBeacon 0
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxDecision

/-- The initial candidate keys on the projected result: every disclosed value of the final core history. -/
noncomputable def initialCtxCands {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    {budget : PqxdhDeploymentInterface.Budget} (_target : Session budget) (_index : Fin (budget.accept + budget.finish)) :
    Option ((RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World) →
      List CtxKey :=
  candsOf (fun _ => initialCandsU)
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxCands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxCands

/-- The closed-form nonce loss of the first Server-to-Beacon cell. -/
noncomputable def initialNonceLoss {budget : PqxdhDeploymentInterface.Budget} (_target : Session budget) (_bit : Bool)
    (_index : Fin (budget.accept + budget.finish)) (_winning : Bool) : ENNReal :=
  nonceLossOf budget .serverToBeacon 0
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialNonceLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialNonceLoss

/-- At depth zero the selected-direction eager world has exactly one cell in each direction. -/
theorem cells_zero :
    CellService.cells (fun other : Direction => if other = .serverToBeacon then 0 + 1 else 1) =
      CellService.cells (fun _ => 1) := by
  congr 1
  funext other
  split <;> rfl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.cells_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.cells_zero

/-- The constant first-cell span fits the selected prefix of the first Server-to-Beacon cell. -/
theorem initial_span_fits {A : Type} (ok : A → Bool) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.SpanFits ok (fun _ _ => 1) .serverToBeacon 0 :=
  fun _ _ => Nat.le_refl 1
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_span_fits' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_span_fits

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}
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
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- The literal CTX challenger at the first Server-to-Beacon cell: one physical startup, its own Ready, one Prepared and the eager world are sampled inside; no winning argument. -/
noncomputable def initialCtxRun : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option ((RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World)) :=
  ctxRunOf (n := n) configuration target index.val identityIndex identifier rng previous
    (initialUpper target bit) adversary (fun _ => initialClientGI) .serverToBeacon 0
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxRun

/-- The unfiltered key-retaining CTX joint with its private nonce-reuse receipt. -/
noncomputable def initialCtxJointU : ProbComp (CtxKey ×
    Option ((RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World) × Bool) :=
  jointUOf ctxDecode setup.source.crypto
    (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index)
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxJointU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxJointU

/-- The checked key-retaining CTX joint. -/
noncomputable def initialCtxJoint : ProbComp (CtxKey ×
    Option ((RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World)) :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint ctxDecode setup.source.crypto
    (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index)
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxJoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxJoint

/-- The probing CTX client of the initial route. -/
noncomputable def initialCtxClient : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient
    (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index)
    (initialCtxCands target index) (initialCtxDecision setup.source guess target bit index winning)
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialCtxClient

/-- The nonce-stopped initial event: the checked CTX joint with the target-key conjunct retained. -/
noncomputable def initialStopped : ProbComp Bool :=
  (fun z => initialCtxDecision setup.source guess target bit index winning z.2 &&
    !decide (z.1 ∈ initialCtxCands target index z.2)) <$>
    initialCtxJoint (n := n) configuration adversary identityIndex identifier rng previous target bit index
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialStopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialStopped

section Bridge
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH

/-- The literal initial cell part is exactly the generic probed atDepth game of the canonical initial client at the first Server-to-Beacon cell: same startup, Prepared, world law, stop, client and key-retaining event. -/
theorem initial_atDepthOf :
    initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
        target bit index winning =
      atDepthOf (n := n) configuration target index.val identityIndex identifier rng previous
        (initialUpper target bit) adversary (fun _ => initialClientGI) .serverToBeacon 0
        (fun publication => initialOk setup.source budget target winning (guess publication) bit)
        (fun _ => initialCandsU) (fun _ _ _ => 1) (fun _ _ => some (.serverToBeacon, 0)) := by
  unfold initialCellPart RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGame
    RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGameAt atDepthOf
  rw [stopFrom_zero target index, cells_zero]
  simp only [Startup.packet]
  congr 1
  funext actual
  cases actual.val.1.ready with
  | none => rfl
  | some ready =>
    dsimp only
    refine congrArg (fun next =>
      RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2 >>= next) ?_
    funext prepared
    rw [CellService.targetProbe_game, CellService.targetProbe_game (span := fun _ _ => 1)]
    refine congrArg (fun next => CellService.cells (fun _ => 1) >>= next) ?_
    funext world
    unfold RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClient
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run, simulateQ_map, Functor.map_map]
    rfl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_atDepthOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_atDepthOf

end Bridge

variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))

include objects ensureInit serverEd in
/-- Exact unfiltered route: the initial cell part's true mass is the unfiltered key-retaining CTX event mass. -/
theorem initial_ctx_route_unfiltered :
    𝒟[initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
        target bit index winning] {true} =
      Pr{let z ← initialCtxJointU (n := n) configuration adversary identityIndex identifier rng previous target bit index}[
        (initialCtxDecision setup.source guess target bit index winning z.2.1 &&
          !decide (z.1 ∈ initialCtxCands target index z.2.1)) = true] := by
  have routed := ctx_route_unfiltered_of (n := n) (configuration := configuration) (target := target)
    (rootIndex := index.val) (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
    (previous := previous) (upper := initialUpper target bit) (work := adversary)
    (upperBefore := fun _ => initialClientGI) (direction := .serverToBeacon) (depth := 0)
    (core := StateGI.core) (refused := some target.2.val)
    (ok := fun publication => initialOk setup.source budget target winning (guess publication) bit)
    (cands := fun _ => initialCandsU)
    (discipline := fun publication => initial_slot_client setup.source budget target winning (guess publication) bit)
    (views := configuration.views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
    (fun _ _ _ => 1) (fun _ _ => some (.serverToBeacon, 0)) (fun _ => initial_span_fits _)
  rw [initial_atDepthOf, ← prEvent_eq_evalDist_singleton]
  exact routed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_ctx_route_unfiltered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_ctx_route_unfiltered

/-- The source-key law: the selected key of the one-cell world paired with the withheld-read slot result has exactly the law of the projected unfiltered CTX joint. -/
theorem initial_key_route :
    EvalDistEq
      (do let world ← CellService.cells (fun _ => 1)
          let key := CellService.keyAt setup.source world (.serverToBeacon, 0)
          (fun result : Option (RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) ×
              AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1.map (fun point => (point, truncate .serverToBeacon 0 world)))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (Startup.ctx (n := n) configuration target index.val identityIndex identifier rng previous
                (initialUpper target bit) adversary (fun _ => initialClientGI) world (stopAt target index)
                .serverToBeacon 0)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      ((fun z => (z.1, z.2.1)) <$>
        initialCtxJointU (n := n) configuration adversary identityIndex identifier rng previous target bit index) := by
  have routed := key_route_of (n := n) (configuration := configuration) (target := target)
    (rootIndex := index.val) (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
    (previous := previous) (upper := initialUpper target bit) (work := adversary)
    (upperBefore := fun _ => initialClientGI) (direction := .serverToBeacon) (depth := 0)
  rw [stopFrom_zero target index, cells_zero] at routed
  exact routed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_key_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_key_route

/-- Exact checked route: the nonce-stopped initial event's true mass is the checked key-retaining CTX event mass. -/
theorem initial_ctx_route_key :
    𝒟[initialStopped (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning] {true} =
      Pr{let z ← initialCtxJoint (n := n) configuration adversary identityIndex identifier rng previous target bit index}[
        (initialCtxDecision setup.source guess target bit index winning z.2 &&
          !decide (z.1 ∈ initialCtxCands target index z.2)) = true] := by
  rw [initialStopped, ← prEvent_eq_evalDist_singleton, prEvent_map]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_ctx_route_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_ctx_route_key

include objects ensureInit serverEd in
/-- The nonce stop costs at most the closed-form nonce loss, with the target-key conjunct on both sides. -/
theorem initial_stop_gap :
    ENNReal.ofReal ((initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
        target bit index winning).boolDistance
      (initialStopped (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)) ≤
      initialNonceLoss target bit index winning := by
  classical
  let decision : CtxKey × Option ((RegistrationNativeExperiment.Public ×
      (Value × StateGI CellService.Handle source KemSK)) × CellService.World) → Bool := fun z =>
    initialCtxDecision setup.source guess target bit index winning z.2 &&
      !decide (z.1 ∈ initialCtxCands target index z.2)
  have flag :
      Pr{let z ← initialCtxJointU (n := n) configuration adversary identityIndex identifier rng previous target bit index}[
        z.2.2 = true] ≤ nonceLossOf budget .serverToBeacon 0 :=
    nonce_flag_of (n := n) configuration target index.val identityIndex identifier rng previous
      (initialUpper target bit) adversary (fun _ => initialClientGI) .serverToBeacon 0
  have gap := nonce_gap_of ctxDecode setup.source.crypto
    (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index) decision
  have routed := initial_ctx_route_unfiltered (n := n) configuration adversary guess identityIndex identifier rng previous
    target bit index winning objects ensureInit serverEd
  have checked := initial_ctx_route_key (n := n) configuration adversary guess identityIndex identifier rng previous
    target bit index winning
  have same :
      (initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
          target bit index winning).boolDistance
        (initialStopped (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning) =
      ((fun z => decision (z.1, z.2.1)) <$>
          initialCtxJointU (n := n) configuration adversary identityIndex identifier rng previous target bit index).boolDistance
        (decision <$> initialCtxJoint (n := n) configuration adversary identityIndex identifier rng previous target bit index) := by
    unfold ProbComp.boolDistance
    rw [routed, checked]
    simp only [← prEvent_eq_evalDist_singleton, prEvent_map]
    rfl
  rw [same]
  exact gap.trans flag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_stop_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initial_stop_gap

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
