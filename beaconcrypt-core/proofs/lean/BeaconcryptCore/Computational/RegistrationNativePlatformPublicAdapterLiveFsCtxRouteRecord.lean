-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteKey

/-! Literal record client instances retain the same publication, full original core and truncated World. The winning bit is absent from the challenger AST. The source-key corollary instantiates the generic component reference only; no native event transfer or after-withheld state equality is inferred. -/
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

/-- Literal original record ledgerG: actual publication server id, original observation last, original Fresh bounds and refused selected provider handle. -/
noncomputable def recordUpper (publication : RegistrationNativeExperiment.Public) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P)
      (StateT (StateG CellService.Handle source KemSK)
        (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
    publication.serverKeyId bounds (some target.2.val)

/-- The actual record challenger uses literal startup/OWN Ready/ONE Prepared/sourceRuntime and original empty core through the generic ctxRunOf. The winning bit cannot affect this AST. -/
noncomputable def ctxRun (_winning : Bool) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World)) :=
  ctxRunOf (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth

/-- Winning is observational bookkeeping only; the complete challenger AST is definitionally the SAME. -/
theorem ctxRun_winning :
    ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth true =
      ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth false := rfl

/-- The record unfiltered joint retains the key, actual optional complete core/result/World and private nonce receipt; fixed ctxDecode is the only instantiation. -/
noncomputable def ctxJointU (winning : Bool) : ProbComp
    (CtxKey × Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World) × Bool) :=
  jointUOf ctxDecode setup.source.crypto
    (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning)

/-- World-first WITHHELD-SLOT COMPONENT reference for the same literal record ledger, keeping selected key and truncated World with every startup branch. -/
noncomputable def recordSourceReference : ProbComp
    (CtxKey × Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World)) := do
  let world ← CellService.cells (fun d => if d = direction then depth + 1 else 1)
  let key := CellService.keyAt setup.source world (direction, depth)
  (fun result : Option (RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) ×
      AdaptiveCtxDynamicKnownKeys.SourceState =>
      (key, result.1.map (fun point => (point, truncate direction depth world)))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component ctxDecode setup.source.crypto key)
      (Startup.ctx (n := n) configuration target index.val identityIndex identifier rng previous
        (recordUpper (source := source) (setup := setup) target bounds) adversary
        (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
        world (stopFrom direction depth) direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource

/-- The literal record source-key law is an instance of the generic component reference. This theorem makes no native event or after-withheld state claim. -/
theorem record_source_key (winning : Bool) :
    EvalDistEq
      (recordSourceReference (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth)
      ((fun result => (result.1, result.2.1)) <$>
        ctxJointU (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning) := by
  exact key_route_of (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth

#guard_full_output_values recordUpper includes [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG]
#guard_full_output_values ctxRun includes [ctxRunOf, recordUpper]
#guard_full_output_values ctxRun excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered]
#guard_full_output_values record_source_key includes [key_route_of]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordUpper
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun_winning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun_winning
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxJointU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxJointU
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordSourceReference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordSourceReference
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.record_source_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.record_source_key
