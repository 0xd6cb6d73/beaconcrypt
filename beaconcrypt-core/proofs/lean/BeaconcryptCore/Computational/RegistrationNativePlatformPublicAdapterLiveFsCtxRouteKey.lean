-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteStartup

/-! The unfiltered CTX wrapper retains its private reuse receipt. Erasing that receipt recovers the SAME component key/result law structurally; the World-retaining source key route is ONE explicit projection of the complete startup joint, not a native after-withheld state assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)

/-- Generic instrumentation wrapper, the ONLY routing declaration with a decoder argument. The protocol client receives neither key nor private nonce-reuse flag. This WP instantiates the wrapper only at ctxDecode. -/
noncomputable def jointUOf (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    {Result : Type} (run : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Result) : ProbComp (CtxKey × Result × Bool) := do
  let key ← $ᵗ CtxKey
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) run).run
    (AdaptiveCtxDynamicKnownKeys.initialSource, false)
  pure (key, result.1, result.2.2)

/-- Erasing ONLY the private instrumentation flag gives the same fixed-decoder component key/result computation. The original full source-state erasure is applied before projecting its result. -/
theorem jointUOf_project {Result : Type} (crypto : Pqxdh.Crypto)
    (run : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Result) :
    (fun result : CtxKey × Result × Bool => (result.1, result.2.1)) <$> jointUOf ctxDecode crypto run =
      (do let key ← $ᵗ CtxKey
          (fun result : Result × AdaptiveCtxDynamicKnownKeys.SourceState => (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode crypto key) run).run
              AdaptiveCtxDynamicKnownKeys.initialSource) := by
  unfold jointUOf
  simp only [map_bind, bind_pure_comp]
  apply congrArg (fun next : CtxKey → ProbComp (CtxKey × Result) => ($ᵗ CtxKey) >>= next)
  funext key
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program
    ctxDecode crypto key run (AdaptiveCtxDynamicKnownKeys.initialSource, false)
  have projected := congrArg (fun computation =>
    (fun result : Result × AdaptiveCtxDynamicKnownKeys.SourceState => (key, result.1)) <$> computation) actual
  simpa only [Functor.map_map, Function.comp_def, Prod.map, id_eq] using projected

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

/-- The averaged WITHHELD-SLOT COMPONENT reference has the same selected-key/optional-complete-upper/truncated-World law as the unfiltered challenger. Both actual startup branches are retained; this is not a native after-withheld state comparison. -/
theorem key_route_of :
    EvalDistEq
      (do let world ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
          let key := CellService.keyAt setup.source world (direction, depth)
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1.map (fun point => (point, truncate direction depth world)))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
              (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore world (stopFrom direction depth) direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      ((fun result => (result.1, result.2.1)) <$>
        jointUOf ctxDecode setup.source.crypto
          (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
            upper work upperBefore direction depth)) := by
  let project : CtxKey ×
      (Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) × AdaptiveCtxDynamicKnownKeys.SourceState) →
      CtxKey × Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) :=
    fun result => (result.1, result.2.1)
  have actual := (slot_joint_world (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore direction depth).map project
  rw [jointUOf_project]
  simpa only [project, map_bind, Functor.map_map, Function.comp_def] using actual

end Actual

#guard_full_output_values jointUOf includes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered]
#guard_full_output_values jointUOf excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked]
#guard_full_output_values jointUOf_project includes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program]
#guard_full_output_values key_route_of includes [slot_joint_world, jointUOf_project]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.jointUOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.jointUOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.jointUOf_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.jointUOf_project
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.key_route_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.key_route_of
