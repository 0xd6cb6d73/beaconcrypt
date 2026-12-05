-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopSchedules

/-! The CTX challenger executes the literal physical startup, OWN Ready, ONE Prepared, then its independent eager World context. Full source-state run laws supply the public startup/World reorder internally; no endpoint caller supplies startup, prepare or builder code. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
open CtxRomAuth

/-- Exact eager context, nonce and next draws, with the selected key absent from the challenger's World presentation. -/
noncomputable def slotWorld (direction : Direction) (depth : Nat) : ProbComp CellService.World :=
  (fun seed => CellIndependence.withResponse seed.1.1 direction seed.1.2.1
    (response default seed.2.1 seed.2.2)) <$> StartupJoint.ambient direction depth

section Actual
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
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

/-- Actual supplied Ready/Prepared continuation uses its SAME sourceRuntime and publication, then retains the complete upper result and truncated World. -/
noncomputable def slotReadyRun (world : CellService.World)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec
      (Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World)) :=
  let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
    configuration ready.initial.created ready.initial.credential target prepared
  (fun result => some ((ready.initial.public, result), truncate direction depth world)) <$>
    ClientRun.ctxRun cfg rootIndex target world (stopFrom direction depth) direction depth
      (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public) previous ready

/-- Literal original startup and one preparation occur before the SAME independent World draw. None stays explicit and makes no preparation/World draw. All coins use the existing explicit CTX coin route; no selected key or decoder/interpreter is an input. -/
noncomputable def ctxRunOf : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World)) := do
  let actual ← Sampling.sample (Startup.packet (n := n) configuration identityIndex identifier rng previous)
  match actual.val.1.ready with
  | none => pure none
  | some ready => do
    let prepared ← Sampling.sample
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
    let world ← Sampling.sample (slotWorld direction depth)
    slotReadyRun configuration target rootIndex previous upper work upperBefore direction depth world ready prepared

attribute [local irreducible] Startup.ctx

/-- Every incoming complete CTX source state is retained through the SAME literal startup/preparation/World, before the actual compiled continuation. No source state is replaced or reset. -/
theorem ctxRunOf_run (key : CtxKey) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction depth)).run before =
      (do let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
          match actual.val.1.ready with
          | none => pure (none, before)
          | some ready => do
            let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
            let world ← slotWorld direction depth
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (slotReadyRun configuration target rootIndex previous upper work upperBefore direction depth world ready prepared)).run before) := by
  unfold ctxRunOf
  rw [Sampling.prefix_source]
  congr 1
  funext actual
  cases found : actual.val.1.ready with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some ready =>
    rw [Sampling.prefix_source]
    apply congrArg (fun next : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK →
      ProbComp (Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) ×
        AdaptiveCtxDynamicKnownKeys.SourceState) =>
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) >>= next)
    funext prepared
    rw [Sampling.prefix_source]

/-- One explicit map of the original whole CTX startup retains the truncated World alongside its same full optional upper result and ENTIRE reached SourceState. -/
theorem startup_truncated_run (world : CellService.World) (key : CtxKey)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
      (result.1.map (fun point => (point, truncate direction depth world)), result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
        (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
          world (stopFrom direction depth) direction depth)).run before =
      (do let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
          match actual.val.1.ready with
          | none => pure (none, before)
          | some ready => do
            let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (slotReadyRun configuration target rootIndex previous upper work upperBefore direction depth world ready prepared)).run before) := by
  rw [Startup.ctx_run]
  simp only [map_bind]
  congr 1
  funext actual
  cases found : actual.val.1.ready with
  | none => simp only [map_pure, Option.map_none]
  | some ready =>
    simp only [map_bind]
    congr 1
    funext prepared
    simp only [slotReadyRun, bind_pure_comp, simulateQ_map, StateT.run_map,
      Functor.map_map, Option.map_some]


/-- Public ACTUAL CTX-side startup/World reorder at every full incoming SourceState. The literal packet/OWN Ready/ONE Prepared are supplied internally; absent startup keeps its source state and discards only the unused independent World draw. -/
theorem ctx_startup_world (key : CtxKey) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    EvalDistEq
      (do let world ← slotWorld direction depth
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
            (result.1.map (fun point => (point, truncate direction depth world)), result.2)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
                world (stopFrom direction depth) direction depth)).run before)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
        (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
          upper work upperBefore direction depth)).run before) := by
  have order := ctx_world_order
    (Startup.packet (n := n) configuration identityIndex identifier rng previous)
    (fun actual => actual.val.1.ready.map (fun ready =>
      (fun prepared => (ready, prepared)) <$>
        RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2))
    (slotWorld direction depth) before
    (fun _ pair world =>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
        (slotReadyRun configuration target rootIndex previous upper work upperBefore direction depth world pair.1 pair.2)).run before)
  rw [ctxRunOf_run]
  simp_rw [startup_truncated_run]
  convert order using 1
  · congr 1
    funext world
    congr 1
    funext actual
    cases actual.val.1.ready <;> simp only [Option.map_none, Option.map_some, bind_map_left]
  · congr 1
    funext actual
    cases actual.val.1.ready <;> simp only [Option.map_none, Option.map_some, bind_map_left]

/-- The selected key, optional complete upper result, truncated World and ENTIRE source state stay together while the CTX challenger performs its literal startup before sampling World. Key is first only on the source/challenger side; the runtime client has no selected-key argument. -/
theorem slot_joint_world :
    EvalDistEq
      (do let world ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt setup.source world (direction, depth)
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, (result.1.map (fun point => (point, truncate direction depth world)), result.2))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore world (stopFrom direction depth) direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let key ← $ᵗ CtxKey
          (fun result => (key, result)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have full := world_truncated_full (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore (stopFrom direction depth) direction depth
  apply full.trans
  let viewed : CellService.World → CtxKey → ProbComp
      (CtxKey × (Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) ×
        AdaptiveCtxDynamicKnownKeys.SourceState)) := fun world key =>
    (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
      (key, (result.1.map (fun point => (point, truncate direction depth world)), result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
        (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
          upper work upperBefore world (stopFrom direction depth) direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource
  have ambient :
      (do let seed ← StartupJoint.ambient direction depth
          let key ← $ᵗ CtxKey
          viewed (CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2)) key) =
      (do let world ← slotWorld direction depth
          let key ← $ᵗ CtxKey
          viewed world key) := by
    simp only [slotWorld, bind_map_left]
  change EvalDistEq
    (do let seed ← StartupJoint.ambient direction depth
        let key ← $ᵗ CtxKey
        viewed (CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2)) key) _
  rw [ambient]
  apply (EvalDistEq.bind_bind_swap (slotWorld direction depth) ($ᵗ CtxKey) viewed).trans
  apply EvalDistEq.bind_right
  intro key
  have mapped := (ctx_startup_world (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore direction depth key AdaptiveCtxDynamicKnownKeys.initialSource).map (fun result => (key, result))
  simpa only [viewed, map_bind, Functor.map_map, Function.comp_def] using mapped

end Actual

#guard_full_output_values ctxRunOf includes [Sampling.sample, slotWorld, slotReadyRun]
#guard_full_output_values ctxRunOf excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered]
#guard_full_output_values startup_truncated_run includes [Startup.ctx_run]
#guard_full_output_values ctxRunOf includes [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler]
#guard_full_output_values ctx_startup_world includes [ctx_world_order, ctxRunOf_run, startup_truncated_run]
#guard_full_output_values slot_joint_world includes [world_truncated_full, ctx_startup_world]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotReadyRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotReadyRun
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRunOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRunOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRunOf_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRunOf_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.startup_truncated_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.startup_truncated_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_startup_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_startup_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slot_joint_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slot_joint_world
