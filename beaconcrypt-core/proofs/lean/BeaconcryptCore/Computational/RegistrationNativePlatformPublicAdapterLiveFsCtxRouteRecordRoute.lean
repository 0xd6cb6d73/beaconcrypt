-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteChecked
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldDefinitions

/-! The concrete record route is an instance of the generic event theorem. Its actual coordinate selector derives SpanFits internally; duplicate selectors are pure Boolean idempotence, so the original atDepth event, all aliases and target-key gate are unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth

private theorem decision_selector {A U : Type}
    (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ok : RegistrationNativeExperiment.Public → A × U → Bool)
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat))
    (direction : Direction) (depth : Nat)
    (r : Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World)) :
    decisionOf fixed (fun publication result => ok publication result &&
      decide (tpos publication result = some (direction, depth))) spans cands tpos direction depth r =
      decisionOf fixed ok spans cands tpos direction depth r := by
  cases r with
  | none => rfl
  | some point =>
    rcases point with ⟨⟨publication, result⟩, world⟩
    simp only [decisionOf, CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
      Bool.and_assoc, Bool.and_self]

private theorem startup_event_selector {A U I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (world : CellService.World)
    (ok : RegistrationNativeExperiment.Public → A × U → Bool)
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat))
    (direction : Direction) (depth : Nat)
    (r : Option (RegistrationNativeExperiment.Public × (A × U))) :
    StartupWithholding.eventK (setup := setup) (world := world)
      (ok := fun publication result => ok publication result &&
        decide (tpos publication result = some (direction, depth)))
      (cands := cands) (direction := direction) (ordinal := depth) spans tpos r =
    StartupWithholding.eventK (setup := setup) (world := world) (ok := ok)
      (cands := cands) (direction := direction) (ordinal := depth) spans tpos r := by
  cases r with
  | none => rfl
  | some point =>
    rcases point with ⟨publication, result⟩
    simp only [StartupWithholding.eventK, CellService.eventK, CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
      Bool.and_assoc, Bool.and_self]

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A : Type}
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
variable (target : Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)


variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))

/-- The generic original native probed game at the effective selector is the literal original record atDepth. Duplicate selector normalization is internal; no source/native state inverse is used. -/
theorem record_atDepthOf :
    EvalDistEq
      (atDepthOf (n := n) configuration target index.val identityIndex identifier rng previous
        (recordUpper (source := source) (setup := setup) target bounds) adversary
        (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth
        (fun _ result => RecordEvent.ok setup.source.crypto budget filter guess target winning result &&
          decide (RecordEvent.position setup.source.crypto budget result = some (direction, depth)))
        (fun _ => RecordEvent.candidates) (fun _ => RecordEvent.span setup.source.crypto budget)
        (fun _ => RecordEvent.position setup.source.crypto budget))
      (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n)
        configuration identityIndex identifier rng bounds adversary budget filter guess previous target index
        direction depth depth winning) := by
  have actual := atDepthOf_world (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth
    (fun _ result => RecordEvent.ok setup.source.crypto budget filter guess target winning result &&
      decide (RecordEvent.position setup.source.crypto budget result = some (direction, depth)))
    (fun _ => RecordEvent.candidates) (fun _ => RecordEvent.span setup.source.crypto budget)
    (fun _ => RecordEvent.position setup.source.crypto budget)
  have original := RecordGame.record_atDepth (n := n) (configuration := configuration)
    (target := target) (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (bounds := bounds) (adversary := adversary) (filter := filter) (guess := guess) (winning := winning)
    index direction depth
  apply actual.trans
  convert original using 1
  apply congrArg (fun next : CellService.World → ProbComp Bool =>
    (CellService.cells (fun other => if other = direction then depth + 1 else 1)) >>= next)
  funext world
  apply congrArg (fun observe : Option (RegistrationNativeExperiment.Public ×
      (A × StateG CellService.Handle source KemSK)) → Bool =>
    observe <$> Startup.native (n := n) configuration target index.val identityIndex identifier rng previous
      (recordUpper (source := source) (setup := setup) target bounds) adversary
      (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
      world (stopFrom direction depth))
  funext result
  rw [startup_event_selector]
  cases result with
  | none => rfl
  | some point => rfl


include objects ensureInit serverEd in
/-- Exact original UNSTOPPED record atDepth event, derived from the generic unfiltered route at BOTH directions and every depth including zero. The selector supplies SpanFits internally; no endpoint span/source/body/nonce premise is introduced. -/
theorem ctx_route_unfiltered :
    Pr{let bit ← (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n)
      configuration identityIndex identifier rng bounds adversary budget filter guess previous target index
      direction depth depth winning)}[bit = true] =
    Pr{let result ← (ctxJointU (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth winning)}[
      (ctxDecision setup.source budget filter guess target index direction depth winning result.2.1 &&
        !decide (result.1 ∈ ctxCands target index result.2.1)) = true] := by
  classical
  have disciplined : ∀ publication, SlotClient
      (recordUpper (source := source) (setup := setup) target bounds publication)
      id (some target.2.val)
      (fun result => RecordEvent.ok setup.source.crypto budget filter guess target winning result &&
        decide (RecordEvent.position setup.source.crypto budget result = some (direction, depth)))
      RecordEvent.candidates := by
    intro publication
    exact RecordEvent.client (crypto := setup.source.crypto) (budget := budget)
      (filter := filter) (guess := guess) (target := target) (winning := winning)
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last publication.serverKeyId bounds
      (some target.2.val)
      (fun result => decide (RecordEvent.position setup.source.crypto budget result = some (direction, depth)))
  have routed := ctx_route_unfiltered_of (n := n) (configuration := configuration) (target := target)
    (rootIndex := index.val) (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (upper := recordUpper (source := source) (setup := setup) target bounds) (work := adversary)
    (upperBefore := fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
    (direction := direction) (depth := depth) (core := id) (refused := some target.2.val)
    (ok := fun _ result => RecordEvent.ok setup.source.crypto budget filter guess target winning result &&
      decide (RecordEvent.position setup.source.crypto budget result = some (direction, depth)))
    (cands := fun _ => RecordEvent.candidates) (discipline := disciplined)
    (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
    (fun _ => RecordEvent.span setup.source.crypto budget)
    (fun _ => RecordEvent.position setup.source.crypto budget)
    (fun _ => record_span_fits setup.source.crypto budget
      (RecordEvent.ok setup.source.crypto budget filter guess target winning) direction depth)
  have actual := record_atDepthOf (n := n) configuration target identityIndex identifier rng previous
    bounds adversary index direction depth filter guess winning
  apply (actual.symm.prEvent_eq (fun bit => bit = true)).trans
  simp only [ctxJointU, ctxRun, ctxDecision, ctxCands, decision_selector] at routed ⊢
  convert routed using 1
  rfl

/-- The record source-key law is the generic full-joint projection at the literal record client. It retains the key and projected full result/core/World, including startup None. -/
theorem key_route :
    EvalDistEq
      (recordSourceReference (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth)
      ((fun result => (result.1, result.2.1)) <$>
        ctxJointU (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning) := by
  exact record_source_key (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning

#guard_full_output_values record_atDepthOf includes [atDepthOf_world, RecordGame.record_atDepth]
#guard_full_output_values ctx_route_unfiltered includes [ctx_route_unfiltered_of, record_span_fits, RecordEvent.client]
#guard_full_output_values key_route includes [record_source_key, key_route_of]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.record_atDepthOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.record_atDepthOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_unfiltered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_unfiltered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.key_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.key_route

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
