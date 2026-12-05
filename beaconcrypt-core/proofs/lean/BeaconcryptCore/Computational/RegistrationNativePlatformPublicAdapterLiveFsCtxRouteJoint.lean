-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentStartupJoint

/-! Public CTX-side startup/World ordering retains the complete source-state result. The selected response is split by the accepted full joint law before ONE explicit projection keeps its key, optional upper result, truncated World and source state. -/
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
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
open CtxRomAuth

/-- The actual slot-opening payload decoder; every routing execution uses this fixed decoder. -/
noncomputable abbrev ctxDecode : AdaptiveCtxReceive.RawDecoder :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder

/-- Removing the selected response leaves exactly its prior cells, independently of every selected response coordinate. -/
theorem truncate_response (world : CellService.World) (direction : Direction)
    (prior : List FullOutput) (output : FullOutput) :
    truncate direction prior.length (CellIndependence.withResponse world direction prior output) =
      { world with cells := Function.update world.cells direction prior } := by
  simp only [truncate, CellIndependence.withResponse, Function.update_self,
    List.take_left, Function.update_idem]

/-- An independent World draw commutes past actual startup and preparation, preserving the entire returned source state. The absent branch discards only that unused independent draw. This algebra takes DATA continuations, not a caller equality or whole-run certificate. -/
theorem ctx_world_order {Input Prepared Result State : Type}
    (startup : ProbComp Input) (prepare : Input → Option (ProbComp Prepared))
    (sample : ProbComp CellService.World) (before : State)
    (body : Input → Prepared → CellService.World → ProbComp (Option (Result × CellService.World) × State)) :
    EvalDistEq
      (do let world ← sample
          let actual ← startup
          match prepare actual with
          | none => pure (none, before)
          | some preparation => do
            let prepared ← preparation
            body actual prepared world)
      (do let actual ← startup
          match prepare actual with
          | none => pure (none, before)
          | some preparation => do
            let prepared ← preparation
            let world ← sample
            body actual prepared world) := by
  apply (EvalDistEq.bind_bind_swap sample startup (fun world actual =>
    match prepare actual with
    | none => pure (none, before)
    | some preparation => do
      let prepared ← preparation
      body actual prepared world)).trans
  apply EvalDistEq.bind_right
  intro actual
  cases selected : prepare actual with
  | none =>
    exact EvalDistEq.bind_const sample (pure (none, before))
  | some preparation =>
    exact EvalDistEq.bind_bind_swap sample preparation (fun world prepared => body actual prepared world)

section Actual
attribute [local irreducible] Startup.ctx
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
variable (stop : Direction → Nat) (direction : Direction)

/-- ONE map of the accepted full joint keeps selected key, optional complete upper result, truncated World and ENTIRE source state together. Both directions and depth zero are included; no startup success or source/World certificate is assumed. -/
theorem world_truncated_full (depth : Nat) :
    EvalDistEq
      (do let world ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt setup.source world (direction, depth)
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, (result.1.map (fun point => (point, truncate direction depth world)), result.2))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              ctxDecode setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore world stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let seed ← StartupJoint.ambient direction depth
          let key ← $ᵗ CtxKey
          let world := CellIndependence.withResponse seed.1.1 direction seed.1.2.1 (response default seed.2.1 seed.2.2)
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, (result.1.map (fun point => (point, truncate direction depth world)), result.2))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              ctxDecode setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore world stop direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have samePrefix (before : CellService.World × RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Cells depth)
      (key : CtxKey) (nonce : NonceOutput) (next : RootOutput) :
      truncate direction depth (CellIndependence.withResponse before.1 direction before.2.1 (response key nonce next)) =
        truncate direction depth (CellIndependence.withResponse before.1 direction before.2.1 (response default nonce next)) := by
    simpa only [before.2.2] using
      (truncate_response before.1 direction before.2.1 (response key nonce next)).trans
        (truncate_response before.1 direction before.2.1 (response default nonce next)).symm
  let project : CellService.World × (CtxKey ×
      (Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState)) →
      CtxKey × (Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) ×
        AdaptiveCtxDynamicKnownKeys.SourceState) := fun result =>
    (result.2.1, (result.2.2.1.map (fun point => (point, truncate direction depth result.1)), result.2.2.2))
  have whole := (StartupJoint.world_full (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore stop direction depth).map project
  simpa only [project, ctxDecode, StartupJoint.ambient, bind_assoc, pure_bind, map_bind,
    Functor.map_map, Function.comp_def, samePrefix] using whole

end Actual

#guard_full_output_values ctx_world_order includes [OracleComp.EvalDistEq.bind_bind_swap]
#guard_full_output_values world_truncated_full includes [StartupJoint.world_full]
#guard_full_output_values world_truncated_full excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate_response
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_world_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_world_order
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.world_truncated_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.world_truncated_full
