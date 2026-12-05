-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteAveraging
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyProbe

/-! Checked CTX stopping is ONLY the map of the original sourceImpl true joint. The original repeated selected nonce refusal stays in that interpreter; no nonce-stopped handle work, admission or freshness condition is introduced. Record decision/candidates/probing and checked maps are literal generic instances. -/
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
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)

/-- EXACT original record decision on the retained World/core; every original history/flag/lineage gate and target selector is retained. -/
noncomputable def ctxDecision {A KemSK : Type} {source : RegistrationNativeMldsa.Source}
    (fixed : FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool)
    (target : Session budget) (_index : Fin (budget.accept + budget.finish))
    (direction : Direction) (depth : Nat) (winning : Bool) :
    Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World) → Bool :=
  decisionOf fixed (fun _ => RecordEvent.ok fixed.crypto budget filter guess target winning)
    (fun _ => RecordEvent.span fixed.crypto budget) (fun _ => RecordEvent.candidates)
    (fun _ => RecordEvent.position fixed.crypto budget) direction depth

/-- EXACT complete final record candidates; index/target are the original public endpoint parameters and do not filter aliases. -/
noncomputable def ctxCands {A KemSK : Type} {source : RegistrationNativeMldsa.Source}
    {budget : PqxdhDeploymentInterface.Budget} (_target : Session budget)
    (_index : Fin (budget.accept + budget.finish)) :
    Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World) → List CtxKey :=
  candsOf (fun _ => RecordEvent.candidates)

section Generic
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
variable (ok : RegistrationNativeExperiment.Public → A × U → Bool)
variable (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)

/-- The checked source joint performs its ORIGINAL repeated selected nonce refusal. This is a CTX-side key-retaining map, not a changed native World game. -/
noncomputable def stoppedOf
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) : ProbComp Bool :=
  (fun result => decisionOf setup.source ok spans cands tpos direction depth result.2 &&
    !decide (result.1 ∈ candsOf cands result.2)) <$>
    RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint ctxDecode setup.source.crypto
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction depth)

/-- Exact checked CTX-side event identity at the fixed Envelope decoder. No native nonce-stop work or fresh-nonce promise is used. -/
theorem ctx_route_key_of
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) :
    Pr{let bit ← (stoppedOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth ok cands spans tpos)}[bit = true] =
    Pr{let result ← (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint ctxDecode setup.source.crypto
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction depth))}[
      (decisionOf setup.source ok spans cands tpos direction depth result.2 &&
        !decide (result.1 ∈ candsOf cands result.2)) = true] := by
  simp only [stoppedOf, prEvent_map]

end Generic
section Record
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

/-- Literal original candidate-probing client at the original record challenger; every candidate is probed in original list order. -/
noncomputable def ctxClient : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient
    (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning)
    (ctxCands target index)
    (ctxDecision setup.source budget filter guess target index direction depth winning)

/-- Original checked CTX joint, retaining the selected key and SAME complete projected record outcome. -/
noncomputable def ctxJoint : ProbComp
    (CtxKey × Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World)) :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint ctxDecode setup.source.crypto
    (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning)

/-- Literal record instance of the checked CTX-side stopped map; all original record gates and the target-key conjunct remain. -/
noncomputable def stoppedAtDepth : ProbComp Bool :=
  (fun result => ctxDecision setup.source budget filter guess target index direction depth winning result.2 &&
    !decide (result.1 ∈ ctxCands target index result.2)) <$>
    ctxJoint (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning

/-- The record checked identity is precisely the generic CTX-side map identity. -/
theorem ctx_route_key :
    Pr{let bit ← (stoppedAtDepth (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth filter guess winning)}[bit = true] =
    Pr{let result ← (ctxJoint (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth winning)}[
      (ctxDecision setup.source budget filter guess target index direction depth winning result.2 &&
        !decide (result.1 ∈ ctxCands target index result.2)) = true] := by
  exact ctx_route_key_of (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
    direction depth (fun _ => RecordEvent.ok setup.source.crypto budget filter guess target winning)
    (fun _ => RecordEvent.candidates) (fun _ => RecordEvent.span setup.source.crypto budget)
    (fun _ => RecordEvent.position setup.source.crypto budget)

end Record

#guard_full_output_values ctxDecision includes [decisionOf, RecordEvent.ok, RecordEvent.span, RecordEvent.position]
#guard_full_output_values ctxCands includes [candsOf, RecordEvent.candidates]
#guard_full_output_values stoppedOf includes [RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint, ctxRunOf, decisionOf, candsOf]
#guard_full_output_values ctxClient includes [RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient, ctxRun, ctxDecision, ctxCands]
#guard_full_output_values ctxJoint includes [RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint, ctxRun]
#guard_full_output_values ctxJoint excludes [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered]
#guard_full_output_values stoppedAtDepth includes [ctxJoint, ctxDecision, ctxCands]
#guard_full_output_values ctx_route_key includes [ctx_route_key_of]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxCands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.stoppedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.stoppedOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_key_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_key_of
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxJoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxJoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.stoppedAtDepth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.stoppedAtDepth
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_key

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
