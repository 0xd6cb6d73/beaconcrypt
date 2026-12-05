-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentStartupWithholding

/-! The selected uniform eager response is split jointly with the ENTIRE actual startup/slot result and source state. This key-retaining analysis reference samples its World before startup and retains explicit None; no original runtime World draw on startup failure is asserted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open CtxRomAuth
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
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
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction)

variable (prior : List FullOutput)

/-- The SAME selected full76 draw gives the independent challenger key after its nonce/next, jointly with the COMPLETE startup/slot output and source state. This includes every original physical startup None outcome. -/
theorem selected_full :
    EvalDistEq
      (do let output ← $ᵗ FullOutput
          let selectedWorld := CellIndependence.withResponse world direction prior output
          let selectedKey := CellService.keyAt setup.source selectedWorld (direction, prior.length)
          (fun result => (selectedWorld, (selectedKey, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto selectedKey)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore selectedWorld stop direction prior.length)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result => (CellIndependence.withResponse world direction prior (response key nonce next), (key, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
                (CellIndependence.withResponse world direction prior (response default nonce next))
                stop direction prior.length)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have split := PqxdhFinalMaterialKeySplit.complete (fun output =>
    let selectedWorld := CellIndependence.withResponse world direction prior output
    let selectedKey := CellService.keyAt setup.source selectedWorld (direction, prior.length)
    (fun result => (selectedWorld, (selectedKey, result))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto selectedKey)
        (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
          upper work upperBefore selectedWorld stop direction prior.length)).run AdaptiveCtxDynamicKnownKeys.initialSource)
  apply split.trans
  apply EvalDistEq.bind_right
  intro nonce
  apply EvalDistEq.bind_right
  intro next
  apply EvalDistEq.bind_right
  intro key
  dsimp only
  have sameResponse : materialChainEquiv.symm ((key, nonce), next) = response key nonce next := rfl
  rw [sameResponse, CellIndependence.key_at,
    Startup.ctx_key_independent (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore world stop direction prior key default nonce next]

/-- The actual two-direction eager World draw and the ENTIRE startup/source result are retained in ONE joint law. Failed startup remains None; this explicit key-retaining reference samples World first. -/
theorem world_full (depth : Nat) :
    EvalDistEq
      (do let selectedWorld ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt setup.source selectedWorld (direction, depth)
          (fun result => (selectedWorld, (key, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore selectedWorld stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let before ← EagerWorld.context direction depth
          let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result => (CellIndependence.withResponse before.1 direction before.2.1 (response key nonce next), (key, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
                (CellIndependence.withResponse before.1 direction before.2.1 (response default nonce next))
                stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  let continuation : CellService.World → ProbComp (CellService.World × (RootOutput ×
      (Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState))) := fun selectedWorld =>
    let key := CellService.keyAt setup.source selectedWorld (direction, depth)
    (fun result => (selectedWorld, (key, result))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
          upper work upperBefore selectedWorld stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource
  have first := (EagerWorld.sampler direction depth).bind_left continuation
  apply first.trans
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro before
  have actual := selected_full (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore before.1 stop direction before.2.1
  simpa only [continuation, before.2.2] using actual

open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Cells)
/-- Existing independent World context, nonce and next draws; the selected challenger key is absent. -/
noncomputable def ambient (direction : Direction) (depth : Nat) :
    ProbComp ((CellService.World × Cells depth) × (NonceOutput × RootOutput)) := do
  let before ← EagerWorld.context direction depth
  let nonce ← $ᵗ NonceOutput
  let next ← $ᵗ RootOutput
  pure (before, (nonce, next))

/-- The CTX-side program samples original public/private startup and eager context with ambient coins. It has NO selected-key argument; the selected key coordinate is the proved dummy presentation only. -/
noncomputable def challenger (depth : Nat) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option (RegistrationNativeExperiment.Public × (A × U))) := do
  let seed ← Sampling.sample (ambient direction depth)
  Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
    (CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2))
    stop direction depth

/-- Literal source execution of the key-free challenger preserves the SAME full ambient draw and ENTIRE reached source state, for every incoming source state. -/
theorem challenger_run (depth : Nat) (key : CtxKey) (beforeSource : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
      (challenger (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore stop direction depth)).run beforeSource =
    (do let seed ← ambient direction depth
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
          RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
          (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
            (CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2))
            stop direction depth)).run beforeSource) := by
  unfold challenger
  rw [Sampling.prefix_source]

attribute [local irreducible] Startup.ctx challenger

/-- ONE complete joint map, retaining the selected key and actual upper result while packaging the independent original ambient prefix. -/
theorem context_joint (depth : Nat) :
    EvalDistEq
      (do let selectedWorld ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt setup.source selectedWorld (direction, depth)
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore selectedWorld stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let seed ← ambient direction depth
          let key ← $ᵗ RootOutput
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
                (CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2))
                stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have whole := world_full (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore stop direction depth
  have mapped := whole.map (fun result : CellService.World × (RootOutput ×
      (Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState)) =>
    (result.2.1, result.2.2.1))
  simpa only [ambient, map_bind, Functor.map_map, bind_assoc, pure_bind] using mapped

/-- The complete startup/world-averaged selected-key and upper-result joint is the challenger's uniform key followed by the SAME key-free CTX program. Includes actual startup None and BOTH directions/depth zero. It is mapped from ONE full joint, never assembled from separate marginals. -/
theorem joint (depth : Nat) :
    EvalDistEq
      (do let selectedWorld ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt setup.source selectedWorld (direction, depth)
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore selectedWorld stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let key ← $ᵗ RootOutput
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (challenger (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have first := context_joint (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore stop direction depth
  let follow := fun (seed : (CellService.World × Cells depth) × (NonceOutput × RootOutput)) (key : RootOutput) =>
    (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
        (key, result.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
          (CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2))
          stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource
  have swapped := OracleComp.EvalDistEq.bind_bind_swap (ambient direction depth) ($ᵗ RootOutput) follow
  have joined := first.trans swapped
  simpa only [follow, map_bind, challenger_run] using joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.selected_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.selected_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.world_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.world_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.ambient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.context_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.context_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.joint

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.selected_full includes [
  BeaconcryptCore.Computational.PqxdhFinalMaterialKeySplit.complete,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_key_independent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.world_full includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.sampler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.selected_full]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.ambient includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.EagerWorld.context]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.prefix_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.context_joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.world_full]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.context_joint,
  OracleComp.EvalDistEq.bind_bind_swap,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret]
