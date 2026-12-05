-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic

/-! The checked and unfiltered CTX executions differ by at most their actual private nonce-reuse probability. The comparison retains the selected key in every decision and averages the same key sample. The actual all-cell exclusion makes the generic and original record nonce losses zero, without adding a client certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

private theorem nonce_gap_key {Result : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec Result) (decision : CtxKey × Result → Bool) (key : CtxKey) :
    ENNReal.ofReal (((fun result => decision (key, result.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) run).run (initialSource, false)).boolDistance
      ((fun result => decision (key, result.1)) <$>
        (simulateQ (sourceImpl true decode crypto key) run).run initialSource)) ≤
      Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) run).run (initialSource, false)}[result.2.2 = true] := by
  have checked := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_program decode crypto key run (initialSource, false)
  have projected :
      (fun result : Result × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State => decision (key, result.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key) run).run (initialSource, false) =
      (fun result : Result × SourceState => decision (key, result.1)) <$>
        (simulateQ (sourceImpl true decode crypto key) run).run initialSource := by
    rw [← checked, Functor.map_map]
    rfl
  have bounded := RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.decision_gap decode crypto key run (initialSource, false)
    (fun result => pure (decision (key, result.1)))
  simp only [bind_pure_comp, prEvent_eq_evalDist_singleton] at bounded
  rw [projected] at bounded
  exact RegistrationNativePlatformPublicAdapterHybridArithmetic.boolDistance_of_close _ _ _ (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_absDiff _ _ _ bounded)

section GenericGap
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
  AdaptiveCtxDynamicKnownKeys.sourceImpl

private theorem unfiltered_decision_average {Result : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec Result) (decision : CtxKey × Result → Bool) :
    (fun result => decision (result.1, result.2.1)) <$> jointUOf decode crypto run =
      (($ᵗ CtxKey) >>= fun key =>
        (fun result : Result × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State => decision (key, result.1)) <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) run).run (initialSource, false)) := by
  simp only [jointUOf, map_bind, bind_pure_comp, Functor.map_map]

private theorem checked_decision_average {Result : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec Result) (decision : CtxKey × Result → Bool) :
    decision <$> RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint decode crypto run =
      (($ᵗ CtxKey) >>= fun key => (fun result : Result × SourceState => decision (key, result.1)) <$>
        (simulateQ (sourceImpl true decode crypto key) run).run initialSource) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint, map_bind,
    bind_pure_comp, Functor.map_map]

private theorem unfiltered_flag_average {Result : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec Result) :
    Pr{let result ← jointUOf decode crypto run}[result.2.2 = true] =
      ∑' key, Pr{let sampled ← ($ᵗ CtxKey)}[sampled = key] *
        Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) run).run (initialSource, false)}[result.2.2 = true] := by
  simp only [jointUOf, bind_pure_comp, prEvent_bind_eq_tsum, prEvent_map]

/-- Any key-retaining terminal decision has gap at most the actual unfiltered nonce-reuse probability. -/
theorem nonce_gap_of {Result : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec Result) (decision : CtxKey × Result → Bool) :
    ENNReal.ofReal (((fun result => decision (result.1, result.2.1)) <$>
      jointUOf decode crypto run).boolDistance (decision <$> RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint decode crypto run)) ≤
      Pr{let result ← jointUOf decode crypto run}[result.2.2 = true] := by
  rw [unfiltered_decision_average, checked_decision_average, unfiltered_flag_average]
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro key _supported
  exact nonce_gap_key decode crypto run decision key

end GenericGap

open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)

/-- The actual generic client excludes nonce reuse at every directional cell. -/
noncomputable def nonceLossOf (_budget : PqxdhDeploymentInterface.Budget)
    (_direction : Direction) (_depth : Nat) : ENNReal := 0

/-- The original record loss is the generic all-cell zero loss at the same parameters. -/
noncomputable def nonceLoss {budget : PqxdhDeploymentInterface.Budget} (_target : Session budget)
    (_index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)
    (_winning : Bool) : ENNReal := nonceLossOf budget direction depth

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth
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
variable (target : Session budget) (rootIndex identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (direction : Direction) (depth : Nat)

/-- Every actual generic client and directional cell has zero unfiltered nonce-event mass. -/
theorem nonce_flag_of :
    Pr{let result ← jointUOf ctxDecode setup.source.crypto (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth)}[result.2.2 = true] ≤
      nonceLossOf budget direction depth := by
  change _ ≤ 0
  apply le_of_eq
  apply prEvent_eq_zero_of_forall_mem_support
  intro result supported marked
  have clear := RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_joint_of
    (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth result supported
  exact Bool.false_ne_true (clear.symm.trans marked)

variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish))
variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))

include objects ensureInit serverEd in
/-- The original probed record games have zero nonce-stopping gap, retaining their target-key conjunct. -/
theorem stop_gap :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n)
      configuration identityIndex identifier rng bounds adversary budget filter guess previous target index
      direction depth depth winning).boolDistance
      (stoppedAtDepth (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess winning)) ≤
      nonceLoss target index direction depth winning := by
  classical
  let decision : CtxKey × Option ((RegistrationNativeExperiment.Public ×
      (A × StateG CellService.Handle source KemSK)) × CellService.World) → Bool := fun result =>
    ctxDecision setup.source budget filter guess target index direction depth winning result.2 &&
      !decide (result.1 ∈ ctxCands target index result.2)
  have flag :
      Pr{let result ← ctxJointU (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning}[result.2.2 = true] ≤
        nonceLossOf budget direction depth := by
    simpa only [ctxJointU, ctxRun] using nonce_flag_of (n := n) configuration target index.val
      identityIndex identifier rng previous (recordUpper (source := source) (setup := setup) target bounds)
      adversary (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth
  have gap := nonce_gap_of ctxDecode setup.source.crypto
    (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning) decision
  have routed := ctx_route_unfiltered (n := n) configuration target identityIndex identifier rng previous
    bounds adversary index direction depth filter guess winning views objects ensureInit serverEd
  have checked := ctx_route_key (n := n) configuration target identityIndex identifier rng previous
    bounds adversary index direction depth filter guess winning
  have same :
      (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n) configuration
        identityIndex identifier rng bounds adversary budget filter guess previous target index direction depth depth winning).boolDistance
        (stoppedAtDepth (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess winning) =
      ((fun result => decision (result.1, result.2.1)) <$>
        ctxJointU (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning).boolDistance
        (decision <$> ctxJoint (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning) := by
    simp only [ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, prEvent_map]
    rw [routed, checked]
  rw [same]
  exact gap.trans flag

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_gap_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_gap_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLossOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLossOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_flag_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_flag_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.stop_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.stop_gap

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_gap_of includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.decision_gap, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average, OracleComp.prEvent_bind_eq_tsum]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLossOf excludes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered, BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_flag_of includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_joint_of, prEvent_eq_zero_of_forall_mem_support]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLossOf]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.stop_gap includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_gap_of, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonce_flag_of, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_unfiltered, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_key]
