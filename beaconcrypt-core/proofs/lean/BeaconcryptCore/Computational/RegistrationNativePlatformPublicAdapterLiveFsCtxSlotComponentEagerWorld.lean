-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentSelectedDraw

/-! The actual two-direction eager sampler is factored into its original initial root/starts, selected prior cells, opposite cell and ONE final selected full76 draw. The resulting full World equality is a distribution law; no fixed-root replacement or selected-key/freshness premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Cells sampleCells)
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf

/-- All actual root/start/opposite-lineage data before the last selected eager response. -/
def otherWorld (world : CellService.World) (direction : Direction) (other : List FullOutput) : CellService.World :=
  ⟨world.root, world.start, fun d => if d = direction then [] else other⟩

/-- The original draw order of every coordinate except the final selected response. -/
noncomputable def context (direction : Direction) (depth : Nat) : ProbComp (CellService.World × Cells depth) := do
  let world ← CellService.initial
  match direction with
  | .serverToBeacon =>
      let prior ← sampleCells depth
      let other ← sampleCells 1
      pure (otherWorld world direction other.1, prior)
  | .beaconToServer =>
      let other ← sampleCells 1
      let prior ← sampleCells depth
      pure (otherWorld world direction other.1, prior)

private theorem response_world (world : CellService.World) (direction : Direction)
    (other prior : List FullOutput) (output : FullOutput) :
    CellIndependence.withResponse (otherWorld world direction other) direction prior output =
      ⟨world.root, world.start, fun d => if d = direction then prior ++ [output] else other⟩ := by
  unfold CellIndependence.withResponse otherWorld
  congr 1
  funext d
  by_cases h : d = direction <;> simp [Function.update, h]

private theorem server_world (world : CellService.World) (other prior : List FullOutput) (output : FullOutput) :
    CellIndependence.withResponse (otherWorld world .serverToBeacon other) .serverToBeacon prior output =
      ⟨world.root, world.start, fun d => match d with
        | .serverToBeacon => prior ++ [output] | .beaconToServer => other⟩ := by
  rw [response_world]
  congr 1
  funext d
  cases d <;> simp

private theorem beacon_world (world : CellService.World) (other prior : List FullOutput) (output : FullOutput) :
    CellIndependence.withResponse (otherWorld world .beaconToServer other) .beaconToServer prior output =
      ⟨world.root, world.start, fun d => match d with
        | .serverToBeacon => other | .beaconToServer => prior ++ [output]⟩ := by
  rw [response_world]
  congr 1
  funext d
  cases d <;> simp

/-- The SAME actual World sampler at stage=depth has exactly one opposite eager cell and depth+1 selected eager cells, including depth zero and both directions. The final selected draw is retained in that complete World. -/
theorem sampler (direction : Direction) (depth : Nat) :
    EvalDistEq
      (CellService.cells (fun d => if d = direction then depth + 1 else 1))
      (do let before ← context direction depth
          let output ← $ᵗ FullOutput
          pure (CellIndependence.withResponse before.1 direction before.2.1 output)) := by
  cases direction with
  | serverToBeacon =>
      have counts : (fun d : Direction => if d = .serverToBeacon then depth + 1 else 1) =
          (fun d => match d with | .serverToBeacon => depth + 1 | .beaconToServer => 1) := by
        funext d
        cases d <;> simp
      rw [counts]
      simp only [CellService.cells, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells,
        context, sampleCells, bind_assoc, pure_bind]
      apply EvalDistEq.bind_right
      intro world
      apply EvalDistEq.bind_right
      intro prior
      have swapped := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ FullOutput) ($ᵗ FullOutput)
        (fun output other => pure (CellIndependence.withResponse
          (otherWorld world .serverToBeacon [other]) .serverToBeacon prior.1 output))
      convert swapped using 1 <;> simp only [server_world, List.nil_append]
      rfl
  | beaconToServer =>
      have counts : (fun d : Direction => if d = .beaconToServer then depth + 1 else 1) =
          (fun d => match d with | .serverToBeacon => 1 | .beaconToServer => depth + 1) := by
        funext d
        cases d <;> simp
      rw [counts]
      simp only [CellService.cells, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells,
        context, sampleCells, bind_assoc, pure_bind]
      apply EvalDistEq.bind_right
      intro world
      apply EvalDistEq.bind_right
      intro other
      apply EvalDistEq.bind_right
      intro prior
      apply EvalDistEq.bind_right
      intro output
      rw [beacon_world]
      rfl

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RawCtxSelectedMessageKdf (response)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A J U : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget} {upperSpec : OracleSpec J}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (stop : Direction → Nat) (direction : Direction) (depth : Nat)
variable (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : OracleComp upperSpec A) (upperBefore : U)
variable (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)

/-- The actual two-direction World sampler has the exact full World/key/execution-state joint law, including both directions at depth zero. Compiled code uses a key-independent presentation; actual private World observations and the unfiltered source component retain the SAME uniform key. -/
theorem joint_full :
    EvalDistEq
      (do let world ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt cfg.setup.source world (direction, depth)
          (fun result => (world, (key, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRunFull cfg rootIndex target world stop direction depth
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let before ← context direction depth
          let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result => (CellIndependence.withResponse before.1 direction before.2.1 (response key nonce next), (key, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRunFull cfg rootIndex target
                (CellIndependence.withResponse before.1 direction before.2.1 (response default nonce next)) stop direction depth
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  let continuation : CellService.World → ProbComp (CellService.World × (RootOutput ×
      (((A × (U × State n source P KemSK)) × Nat) × AdaptiveCtxDynamicKnownKeys.SourceState))) := fun world =>
    let key := CellService.keyAt cfg.setup.source world (direction, depth)
    (fun result => (world, (key, result))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
        (ClientRun.ctxRunFull cfg rootIndex target world stop direction depth
          upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource
  have first := (sampler direction depth).bind_left continuation
  apply first.trans
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro before
  have actual := SelectedDraw.joint_full cfg rootIndex target before.1 stop direction before.2.1
    upper work upperBefore previous ready
  simpa only [continuation, before.2.2] using actual

/-- Explicitly mapping the same full joint retains the actual World, selected key and complete upper output/state together. No joint is inferred from separate marginals. -/
theorem joint_world :
    EvalDistEq
      (do let world ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt cfg.setup.source world (direction, depth)
          (fun result : (A × U) × AdaptiveCtxDynamicKnownKeys.SourceState => (world, (key, result.1))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRun cfg rootIndex target world stop direction depth
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let before ← context direction depth
          let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result : (A × U) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (CellIndependence.withResponse before.1 direction before.2.1 (response key nonce next), (key, result.1))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRun cfg rootIndex target
                (CellIndependence.withResponse before.1 direction before.2.1 (response default nonce next)) stop direction depth
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have whole := joint_full cfg rootIndex target stop direction depth upper work upperBefore previous ready
  have mapped := whole.map (fun result : CellService.World × (RootOutput ×
      (((A × (U × State n source P KemSK)) × Nat) × AdaptiveCtxDynamicKnownKeys.SourceState)) =>
    (result.1, (result.2.1, (result.2.2.1.1.1, result.2.2.1.1.2.1))))
  simpa only [map_bind, ClientRun.ctxRun, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.otherWorld' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.otherWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.sampler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.sampler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_world

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.otherWorld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.World.mk]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.context includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.otherWorld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.sampler includes [
  OracleComp.EvalDistEq.bind_bind_swap]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_full includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.sampler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_full]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_world includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.joint_full,
  EvalDistEq.map]
