-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-! The original live record CTX hop keeps the target-key test through the nonce comparison and exact checked route. The existing privacy-and-alias comparison then reaches the ordinary random view for the same client and public bills. The finite loss contains precisely privacy, material alias and nonce terms. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsEvents (LiveRespects depthBound)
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
variable (target : Session budget) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (fresh : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish))
variable (direction : Direction) (depth : Nat)
variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)

/-- The original probing client is interpreted in the ordinary CTX random view, with startup already inside its program. -/
noncomputable def ideal : ProbComp Bool :=
  AdaptiveCtxPrivacyGuard.randomView ctxDecode (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
    (ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning))

/-- The unchanged material-key alias loss uses the same client and public hash/seal allowances. -/
noncomputable def aliasLoss (qRead : Nat) : ENNReal :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss ctxDecode setup.source.crypto
    (ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash budget qRead)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal budget)

/-- The complete finite CTX loss charges privacy, material alias and nonce loss once. -/
noncomputable def ctxLoss (qRead : Nat) : ENNReal :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss ctxDecode setup.source.crypto fallback
    (ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash budget qRead)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal budget)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qRaw budget) +
  aliasLoss (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning qRead +
  RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss target index direction depth winning

/-- The material alias loss is finite at every public budget. -/
theorem aliasLoss_ne_top (qRead : Nat) :
    aliasLoss (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning qRead ≠ ⊤ :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_ne_top _ _ _ _ _

/-- All three specified loss terms are finite, without a nonce-counter threshold premise. -/
theorem ctxLoss_ne_top (qRead : Nat) :
    ctxLoss (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning fallback qRead ≠ ⊤ := by
  unfold ctxLoss
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss_ne_top _ _ _ _ _ _ _
  · exact aliasLoss_ne_top (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning qRead
  · simp [RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss,
      RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLossOf]

include objects ensureInit serverEd in
/-- The original record event reaches the specified ideal view within exactly privacy plus alias plus nonce loss. -/
theorem ctx_hop (qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (_within : depth < depthBound budget) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n)
      configuration identityIndex identifier rng fresh adversary budget filter guess previous target index
      direction depth depth winning).boolDistance
      (ideal (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning)) ≤
      ctxLoss (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning fallback qRead := by
  classical
  have bills := RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds (n := n) configuration target
    identityIndex identifier rng previous fresh adversary index direction depth filter guess winning qRead respects
  have count := RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint (n := n) configuration target
    identityIndex identifier rng previous fresh adversary index direction depth winning qRead respects
  have candidate_allowance : RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead ≤
      RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash budget qRead := by
    exact Nat.le_add_left _ _
  have privacy := RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias ctxDecode setup.source.crypto fallback
    (ctxRun (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth winning)
    (ctxCands target index) (ctxDecision setup.source budget filter guess target index direction depth winning)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash budget qRead)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal budget)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qRaw budget)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash budget qRead)
    bills.1 bills.2.1 bills.2.2.1
    (fun result supported => (count result supported).trans candidate_allowance)
  have route := ctx_route_key (n := n) configuration target identityIndex identifier rng previous fresh adversary
    index direction depth filter guess winning
  have middle :
      ENNReal.ofReal ((stoppedAtDepth (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning).boolDistance
        (ideal (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning)) ≤
      RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss ctxDecode setup.source.crypto fallback
        (ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash budget qRead)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal budget)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qRaw budget) +
      aliasLoss (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning qRead := by
    simp only [ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton]
    rw [route]
    exact privacy
  have nonce := RegistrationNativePlatformPublicAdapterLiveFsNonceBound.stop_gap (n := n) configuration target
    identityIndex identifier rng previous direction depth fresh adversary index filter guess winning views objects ensureInit serverEd
  have triangle := ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle
    (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n) configuration identityIndex identifier rng fresh adversary budget filter guess previous target index direction depth depth winning)
    (stoppedAtDepth (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning)
    (ideal (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning))
  dsimp only [ProbComp.boolDistance] at triangle
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at triangle
  refine triangle.trans ((add_le_add nonce middle).trans_eq ?_)
  simp only [ctxLoss, add_assoc, add_comm]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss_ne_top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss_ne_top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctx_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctx_hop

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal includes [BeaconcryptCore.Computational.AdaptiveCtxPrivacyGuard.randomView, BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.decisionClient, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxClient]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss_ne_top includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_ne_top]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss_ne_top includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss_ne_top, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.aliasLoss_ne_top]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctx_hop includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceBound.stop_gap, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctx_route_key, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint, BeaconcryptCore.Computational.AdaptiveCtxFullOutputValidation.validationReduction]
