-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-! The CTX hop of the initial payload at the first Server-to-Beacon cell. The initial first-cell game is first replaced by its nonce-stopped form at the closed-form nonce loss; the stopped game is exactly the checked CTX event in which the hidden target key is still compared with every disclosed candidate; the accepted privacy-and-alias comparison then reaches the ordinary random view of the same probing client. The finite loss charges CTX privacy, the material-key alias term and the nonce term once each, at the initial public bills and the fixed slot-opening decoder, with the forgery fallback left free. The startup is sampled inside the CTX challenger, so no startup average is needed. Averaging over the original uniform bit gives the CTX field of the one-cell telescope. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds (initialQHash initialQSeal initialQRaw initial_bounds
  initial_cands_probe)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHop (initialCellPart)
open RegistrationNativePlatformPublicAdapterLiveFsInitialRoot (initialCellAvg bit_mean)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterHybridArithmetic (distance_of_average)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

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
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
/- The generic initial-game objects, startup check and Ed contract: instantiated only by the endpoint (F-WP46/F-WP47). The
Configuration getters of the native route are fields of `configuration` and are discharged inside the accepted route. -/
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))

/-- The initial probing CTX client interpreted in the ordinary CTX random view; the startup is inside its program. -/
noncomputable def initialIdeal : ProbComp Bool :=
  AdaptiveCtxPrivacyGuard.randomView ctxDecode (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
    (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning))
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdeal

/-- The complete finite CTX loss of the initial hop: privacy at the initial bills, the material-key alias term at the probe-inclusive hash bill and the seal bill, and the closed-form nonce loss, each once. -/
noncomputable def initialCtxLoss (qRead : Nat) : ENNReal :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss ctxDecode setup.source.crypto fallback
    (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)
    (initialQHash budget qRead) (initialQSeal budget qRead) (initialQRaw budget qRead) +
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss ctxDecode setup.source.crypto
    (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)
    (initialQHash budget qRead) (initialQSeal budget qRead) +
  initialNonceLoss target bit index winning
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLoss

/-- The initial CTX loss is finite at every public budget and read cap. -/
theorem initialCtxLoss_ne_top (qRead : Nat) :
    initialCtxLoss (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning
      fallback qRead ≠ ⊤ := by
  unfold initialCtxLoss
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss_ne_top _ _ _ _ _ _ _
  · exact RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_ne_top _ _ _ _ _
  · simp [initialNonceLoss, RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLossOf]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLoss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLoss_ne_top

include objects ensureInit serverEd in
/-- The initial first-cell game reaches the initial CTX random view within exactly privacy plus alias plus nonce loss: the nonce stop, the exact key-retaining checked route, and the privacy-and-alias comparison at the initial bills. -/
theorem initial_ctx (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ENNReal.ofReal ((initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
        target bit index winning).boolDistance
      (initialIdeal (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)) ≤
      initialCtxLoss (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning
        fallback qRead := by
  classical
  have bills := initial_bounds (n := n) configuration adversary guess identityIndex identifier rng previous target bit index
    winning ⟨0, 0⟩ qRead bounded
  dsimp only at bills
  have count := initial_cands_probe (n := n) configuration adversary identityIndex identifier rng previous target bit index
    qRead bounded
  have privacy := RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias ctxDecode setup.source.crypto fallback
    (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index)
    (initialCtxCands target index) (initialCtxDecision setup.source guess target bit index winning)
    (initialQHash budget qRead) (initialQSeal budget qRead) (initialQRaw budget qRead) (initialQHash budget qRead)
    bills.1 bills.2.1 bills.2.2.1 count
  have route := initial_ctx_route_key (n := n) configuration adversary guess identityIndex identifier rng previous
    target bit index winning
  have middle :
      ENNReal.ofReal ((initialStopped (n := n) configuration adversary guess identityIndex identifier rng previous
          target bit index winning).boolDistance
        (initialIdeal (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)) ≤
      RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss ctxDecode setup.source.crypto fallback
        (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)
        (initialQHash budget qRead) (initialQSeal budget qRead) (initialQRaw budget qRead) +
      RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss ctxDecode setup.source.crypto
        (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)
        (initialQHash budget qRead) (initialQSeal budget qRead) := by
    simp only [ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton] at route ⊢
    rw [route]
    exact privacy
  have nonce := initial_stop_gap (n := n) configuration adversary guess identityIndex identifier rng previous
    target bit index winning objects ensureInit serverEd
  have triangle := ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle
    (initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning)
    (initialStopped (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning)
    (initialIdeal (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning))
  dsimp only [ProbComp.boolDistance] at triangle
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at triangle
  refine triangle.trans ((add_le_add nonce middle).trans_eq ?_)
  simp only [initialCtxLoss, add_assoc, add_comm]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initial_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initial_ctx

/-- The initial CTX random view on the original uniform bit. -/
noncomputable def initialIdealAvg : ProbComp Bool := do
  let selected ← $ᵗ Bool
  initialIdeal (n := n) configuration adversary guess identityIndex identifier rng previous target selected index winning
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdealAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdealAvg

/-- Exactly one half of each per-bit initial CTX loss. -/
noncomputable def initialCtxLossAvg (qRead : Nat) : ENNReal :=
  (2 : ENNReal)⁻¹ * ∑ selected : Bool,
    initialCtxLoss (n := n) configuration adversary guess identityIndex identifier rng previous target selected index winning
      fallback qRead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLossAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLossAvg

/-- The averaged initial CTX loss is finite. -/
theorem initialCtxLossAvg_ne_top (qRead : Nat) :
    initialCtxLossAvg (n := n) configuration adversary guess identityIndex identifier rng previous target index winning
      fallback qRead ≠ ⊤ := by
  unfold initialCtxLossAvg
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) (ENNReal.sum_ne_top.mpr fun selected _ => ?_)
  exact initialCtxLoss_ne_top (n := n) configuration adversary guess identityIndex identifier rng previous target selected
    index winning fallback qRead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLossAvg_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLossAvg_ne_top

include objects ensureInit serverEd in
/-- The CTX field of the one-cell initial telescope at the first Server-to-Beacon cell: the per-bit CTX hop averaged over the same original uniform bit as the first-cell game. -/
theorem ctx_hop_avg (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ENNReal.ofReal ((initialCellAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess
        target index winning).boolDistance
      (initialIdealAvg (n := n) configuration adversary guess identityIndex identifier rng previous target index winning)) ≤
      initialCtxLossAvg (n := n) configuration adversary guess identityIndex identifier rng previous target index winning
        fallback qRead := by
  simpa only [initialCellAvg, initialIdealAvg, initialCtxLossAvg, bit_mean] using
    distance_of_average ($ᵗ Bool)
      (fun selected => initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
        target selected index winning)
      (fun selected => initialIdeal (n := n) configuration adversary guess identityIndex identifier rng previous
        target selected index winning)
      (fun selected => initialCtxLoss (n := n) configuration adversary guess identityIndex identifier rng previous
        target selected index winning fallback qRead)
      (fun selected _ => initial_ctx (n := n) configuration adversary guess identityIndex identifier rng previous
        target selected index winning fallback objects ensureInit serverEd qRead bounded)
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.ctx_hop_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.ctx_hop_avg

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx
