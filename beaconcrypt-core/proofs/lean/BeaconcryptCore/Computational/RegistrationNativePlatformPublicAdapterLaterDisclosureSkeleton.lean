-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents
import BeaconcryptCore.Computational.RegistrationNativeRecordViewFullOutputCrypto
import BeaconcryptCore.Computational.RegistrationNativeWeightedRecordView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullOutputSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! Top-down composition of the archival later-disclosure LR and APP bounds from named hop propositions. This module is a skeleton: each `…Hyp` below is a named proposition whose body is the exact statement that a later work package proves about the actual archival game of `LaterDisclosureEvents`, and the final endpoint must discharge every one of them; no final endpoint may carry them as premises.

For every target `t` of `TargetCoordinates.Target budget` and event client `w` (`true`: winning, `false`: eligibility) the chain has four games: the per-target share `lorShare t w` of the actual archival run, an intermediate game `mid t w` (later the uniform-root indexed experiment), the record view of a World client `work t` under real record keys, and the same view under random record keys. `PrefixHyp` and `MiddleHyp` bound the first two distances by `prefixLoss` and `middleLoss`. The third distance is not assumed: `record_hop` proves it from `RecordHyp` (the record-count bound and weighted category bills of `work t`) by the existing full-output record lift `RegistrationNativeRecordViewFullOutputCrypto.random_bound`, with loss `recordLoss` = chain + full-output CTX integrity + CTX privacy. `FairHyp` is ideal fairness of the random-key view. `CoverHyp` and `MassHyp` split the broad event into the disjoint canonical target shares plus the residual charged once by the existing signature-origin loss `FullOutputSecurity.originLoss`. `lor_of_hops` combines them through `HybridArithmetic.target_of_hops` and `centered_of_cover` into both directions of the centered LR bound with winning weight 1 and eligibility weight 1/2.

The APP corollary has the same shape with the APP record view `appView` (the selector/winning view pair of `RegistrationNativeWeightedRecordView`), its own intermediate game and losses, the same World client and bills, the fresh-byte baseline hypothesis `AppFreshHyp` at weight `256^-min`, and `app_of_hops` through `app_target_of_hops` and `app_of_cover`.

The intermediate games, the World client `work`, its outcome state `EA`, its World size, the record codec, the sender route and the bills are parameters, so the skeleton does not depend on how the middle hop is built. The only further premise of the composition theorems is the existing source key-schedule correctness `SourceFullCorrect`, which the existing full-output endpoints also carry. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open RegistrationNativeRecordPackage (View client ctx)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEvents (lorBroad lorShare appBroad appShare)

/-! ### Record layer of the World client (no source or platform parameter) -/

variable {I KemSK P E R Error Value Out Reader Response EA : Type} {base : OracleSpec I}
variable {source : RegistrationNativeMldsa.Source} {size : Nat}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
variable (work : Target budget → OracleComp (WorldSpec size) (RegistrationNativeEntropyRun.Outcome EA (Value × Out)))
variable (bill : Target budget → BudgetKind → Nat)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "base256" => ((256 ^ bounds.min : Nat) : ℝ≥0∞)⁻¹

/-- Record-lift side conditions of the World client at every target: its record requests respect `budget`, and its record schedule is bounded by `bill target kind` in every cost category. Discharged by the bills work package. -/
def RecordHyp : Prop := ∀ target : Target budget,
  PqxdhRecordLiftLaterWorlds.RecordBounded budget (client (work target)) ∧
    ∀ kind, PqxdhRecordLiftCtxProgramBounds.Weighted (categoryCost kind)
      (PqxdhRecordLiftProtocol.schedule codec.frameRead route (client (work target)) PqxdhRecordLiftProtocol.initialControl)
      (bill target kind)

/-- Record-layer loss of one Boolean view of the World client at one target: chain-key loss, full-output CTX integrity loss billed by `bill target .hash` and `bill target .raw`, and CTX privacy loss. -/
noncomputable def observedLoss (observe : View size EA (Value × Out) → Bool) (target : Target budget) : ℝ≥0∞ :=
  RegistrationNativeRecordViewCrypto.chainLoss setup codec route (work target) budget observe setup.hmac +
    RegistrationNativeRecordViewFullOutputCrypto.authLoss setup codec route (work target) budget observe fallback
      (bill target .hash) (bill target .raw) +
    RegistrationNativeRecordViewCrypto.privacyLoss setup codec route (work target) budget observe

/-- The record hop for any Boolean view: real record keys versus random record keys, proved from `RecordHyp` by the existing full-output record lift. -/
theorem observed_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (records : RecordHyp budget codec route work bill) (observe : View size EA (Value × Out) → Bool) (target : Target budget) :
    ENNReal.ofReal ((observe <$> RegistrationNativeRecordViewCrypto.real setup codec route (work target)).boolDistance
      (observe <$> ctx (fun _ => .random) setup codec route (work target))) ≤
      observedLoss setup budget codec route fallback work bill observe target :=
  RegistrationNativeRecordViewFullOutputCrypto.random_bound setup codec route (work target) budget observe
    (records target).1 (bill target) (records target).2 setup.hmac correct fallback

section LorRecord
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
variable (mid : Target budget → Bool → ProbComp Bool) (middleLoss : Target budget → Bool → ℝ≥0∞)
local notation "lrView" => RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess

/-- Middle hop: the intermediate game is within `middleLoss` of the LR record view of the World client under real record keys. Discharged by the middle-hop work packages. -/
def MiddleHyp : Prop := ∀ (target : Target budget) (winning : Bool),
  ENNReal.ofReal ((mid target winning).boolDistance
    (lrView target winning <$> RegistrationNativeRecordViewCrypto.real setup codec route (work target))) ≤
    middleLoss target winning

/-- Ideal fairness: under random record keys the winning view has exactly half the probability of the eligibility view. Discharged by the designation and fairness work package. -/
def FairHyp : Prop := ∀ target : Target budget,
  𝒟[lrView target true <$> ctx (fun _ => .random) setup codec route (work target)] {true} =
    2⁻¹ * 𝒟[lrView target false <$> ctx (fun _ => .random) setup codec route (work target)] {true}

/-- The per-target record loss of the LR view. -/
noncomputable def recordLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  observedLoss setup budget codec route fallback work bill (lrView target winning) target

/-- The LR record hop, proved (not assumed) from `RecordHyp`. -/
theorem record_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (records : RecordHyp budget codec route work bill) (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((lrView target winning <$> RegistrationNativeRecordViewCrypto.real setup codec route (work target)).boolDistance
      (lrView target winning <$> ctx (fun _ => .random) setup codec route (work target))) ≤
      recordLoss setup serverKeyId budget codec route fallback work bill filter guess target winning :=
  observed_hop setup budget codec route fallback work bill correct records (lrView target winning) target
end LorRecord

section AppRecord
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
variable (appMid : Target budget → Bool → ProbComp Bool) (appMiddleLoss : Target budget → Bool → ℝ≥0∞)

/-- The APP record view at one target: the claimed-and-fresh winning view (`true`) and the target selector view (`false`) of `RegistrationNativeWeightedRecordView`, over (first value, post output). -/
noncomputable def appView (target : Target budget) (winning : Bool) : View size EA (Value × Out) → Bool :=
  if winning then RegistrationNativeWeightedRecordView.winning setup.source.crypto canonical serverKeyId budget claim target
    else RegistrationNativeWeightedRecordView.selection setup.source.crypto canonical serverKeyId budget claim target

/-- APP middle hop to the APP record view of the same World client under real record keys. Discharged by the middle-hop work packages. -/
def AppMiddleHyp : Prop := ∀ (target : Target budget) (winning : Bool),
  ENNReal.ofReal ((appMid target winning).boolDistance
    (appView setup serverKeyId budget claim target winning <$> RegistrationNativeRecordViewCrypto.real setup codec route (work target))) ≤
    appMiddleLoss target winning

/-- APP fresh-byte baseline under random record keys: the winning view is at most `256^-min` times the selector view. Discharged by the APP designation work package. -/
def AppFreshHyp : Prop := ∀ target : Target budget,
  𝒟[appView setup serverKeyId budget claim target true <$> ctx (fun _ => .random) setup codec route (work target)] {true} ≤
    base256 * 𝒟[appView setup serverKeyId budget claim target false <$> ctx (fun _ => .random) setup codec route (work target)] {true}

/-- The per-target record loss of the APP view. -/
noncomputable def appRecordLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  observedLoss setup budget codec route fallback work bill (appView setup serverKeyId budget claim target winning) target

/-- The APP record hop, proved (not assumed) from `RecordHyp`. -/
theorem app_record_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (records : RecordHyp budget codec route work bill) (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((appView setup serverKeyId budget claim target winning <$>
        RegistrationNativeRecordViewCrypto.real setup codec route (work target)).boolDistance
      (appView setup serverKeyId budget claim target winning <$> ctx (fun _ => .random) setup codec route (work target))) ≤
      appRecordLoss setup serverKeyId budget codec route fallback work bill claim target winning :=
  observed_hop setup budget codec route fallback work bill correct records
    (appView setup serverKeyId budget claim target winning) target
end AppRecord

/-! ### Source-side hypotheses and the composition -/

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (rng : R)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (previous : P)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)
local notation "originTerm" => RegistrationNativePlatformPublicAdapterFullOutputSecurity.originLoss configuration identityIndex
  serverKeyId bounds first budget previous edFallback ordinaryFallback

section Lor
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
variable (mid : Target budget → Bool → ProbComp Bool) (prefixLoss middleLoss : Target budget → Bool → ℝ≥0∞)
local notation "lrView" => RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess
local notation "broadOf" => lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess
local notation "shareOf" => lorShare configuration identityIndex serverKeyId rng bounds first second budget previous filter guess

/-- Coverage: each broad LR event is at most the signature-origin loss plus the sum of its canonical target shares. Discharged by the coverage work package. -/
def CoverHyp : Prop := ∀ winning : Bool,
  𝒟[broadOf winning] {true} ≤ originTerm + ∑ target : Target budget, 𝒟[shareOf target winning] {true}

/-- Mass: the canonical target shares are disjoint inside the broad LR event. Discharged by the coverage work package. -/
def MassHyp : Prop := ∀ winning : Bool,
  ∑ target : Target budget, 𝒟[shareOf target winning] {true} ≤ 𝒟[broadOf winning] {true}

/-- Prefix hop: the actual archival target share is within `prefixLoss` of the intermediate game. Discharged by the prefix work package. -/
def PrefixHyp : Prop := ∀ (target : Target budget) (winning : Bool),
  ENNReal.ofReal ((shareOf target winning).boolDistance (mid target winning)) ≤ prefixLoss target winning

/-- The archival later-disclosure LR bound from the named hop propositions: both centered directions, with the origin loss charged once and per-target losses `prefixLoss + middleLoss + recordLoss` at weight 1 (winning) and 1/2 (eligibility). -/
theorem lor_of_hops (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (cover : CoverHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous
      edFallback ordinaryFallback filter guess)
    (mass : MassHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous filter guess)
    (prefixHop : PrefixHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous
      filter guess mid prefixLoss)
    (middleHop : MiddleHyp setup serverKeyId budget codec route work filter guess mid middleLoss)
    (records : RecordHyp budget codec route work bill)
    (fair : FairHyp setup serverKeyId budget codec route work filter guess) :
    (𝒟[broadOf true] {true} ≤ 2⁻¹ * 𝒟[broadOf false] {true} + originTerm +
        (∑ target : Target budget, (prefixLoss target true + middleLoss target true +
          recordLoss setup serverKeyId budget codec route fallback work bill filter guess target true)) +
        2⁻¹ * ∑ target : Target budget, (prefixLoss target false + middleLoss target false +
          recordLoss setup serverKeyId budget codec route fallback work bill filter guess target false)) ∧
    (2⁻¹ * 𝒟[broadOf false] {true} ≤ 𝒟[broadOf true] {true} + originTerm +
        (∑ target : Target budget, (prefixLoss target true + middleLoss target true +
          recordLoss setup serverKeyId budget codec route fallback work bill filter guess target true)) +
        2⁻¹ * ∑ target : Target budget, (prefixLoss target false + middleLoss target false +
          recordLoss setup serverKeyId budget codec route fallback work bill filter guess target false)) :=
  RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_cover
    (fun winning => 𝒟[broadOf winning] {true}) (fun target winning => 𝒟[shareOf target winning] {true}) originTerm
    (fun target winning => prefixLoss target winning + middleLoss target winning +
      recordLoss setup serverKeyId budget codec route fallback work bill filter guess target winning)
    cover mass fun target =>
      RegistrationNativePlatformPublicAdapterHybridArithmetic.target_of_hops (shareOf target) (mid target)
        (fun winning => lrView target winning <$> RegistrationNativeRecordViewCrypto.real setup codec route (work target))
        (fun winning => lrView target winning <$> ctx (fun _ => .random) setup codec route (work target))
        (prefixLoss target) (middleLoss target)
        (recordLoss setup serverKeyId budget codec route fallback work bill filter guess target)
        (prefixHop target) (middleHop target)
        (record_hop setup serverKeyId budget codec route fallback work bill filter guess correct records target) (fair target)
end Lor

section App
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
variable (appMid : Target budget → Bool → ProbComp Bool) (appPrefixLoss appMiddleLoss : Target budget → Bool → ℝ≥0∞)
local notation "appBroadOf" => appBroad configuration identityIndex serverKeyId rng bounds first second budget previous claim
local notation "appShareOf" => appShare configuration identityIndex serverKeyId rng bounds first second budget previous claim

/-- APP coverage: the APP claim event is at most the signature-origin loss plus the sum of the per-target winning events. Discharged by the coverage work package. -/
def AppCoverHyp : Prop :=
  𝒟[appBroadOf] {true} ≤ originTerm + ∑ target : Target budget, 𝒟[appShareOf target true] {true}

/-- APP selector mass: the per-target selector events are disjoint. Discharged by the coverage work package. -/
def AppMassHyp : Prop := ∑ target : Target budget, 𝒟[appShareOf target false] {true} ≤ 1

/-- APP prefix hop. Discharged by the prefix work package. -/
def AppPrefixHyp : Prop := ∀ (target : Target budget) (winning : Bool),
  ENNReal.ofReal ((appShareOf target winning).boolDistance (appMid target winning)) ≤ appPrefixLoss target winning

/-- The archival later-disclosure APP bound from the named hop propositions: the origin loss once, one fresh-byte baseline `256^-min`, and per-target losses at weight 1 (winning) and `256^-min` (selector). -/
theorem app_of_hops (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (cover : AppCoverHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous
      edFallback ordinaryFallback claim)
    (mass : AppMassHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous claim)
    (prefixHop : AppPrefixHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous
      claim appMid appPrefixLoss)
    (middleHop : AppMiddleHyp setup serverKeyId budget codec route work claim appMid appMiddleLoss)
    (records : RecordHyp budget codec route work bill)
    (fresh : AppFreshHyp setup serverKeyId bounds budget codec route work claim) :
    𝒟[appBroadOf] {true} ≤ originTerm + base256 +
      (∑ target : Target budget, (appPrefixLoss target true + appMiddleLoss target true +
        appRecordLoss setup serverKeyId budget codec route fallback work bill claim target true)) +
      base256 * ∑ target : Target budget, (appPrefixLoss target false + appMiddleLoss target false +
        appRecordLoss setup serverKeyId budget codec route fallback work bill claim target false) :=
  RegistrationNativePlatformPublicAdapterHybridArithmetic.app_of_cover
    (𝒟[appBroadOf] {true}) (fun target winning => 𝒟[appShareOf target winning] {true}) originTerm base256
    (fun target winning => appPrefixLoss target winning + appMiddleLoss target winning +
      appRecordLoss setup serverKeyId budget codec route fallback work bill claim target winning)
    cover mass fun target =>
      RegistrationNativePlatformPublicAdapterHybridArithmetic.app_target_of_hops (appShareOf target) (appMid target)
        (fun winning => appView setup serverKeyId budget claim target winning <$>
          RegistrationNativeRecordViewCrypto.real setup codec route (work target))
        (fun winning => appView setup serverKeyId budget claim target winning <$>
          ctx (fun _ => .random) setup codec route (work target))
        (appPrefixLoss target) (appMiddleLoss target)
        (appRecordLoss setup serverKeyId budget codec route fallback work bill claim target) base256
        (prefixHop target) (middleHop target)
        (app_record_hop setup serverKeyId budget codec route fallback work bill claim correct records target) (fresh target)
end App

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.RecordHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.RecordHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.observedLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.observedLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.observed_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.observed_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.MiddleHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.MiddleHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.FairHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.FairHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.recordLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.recordLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.record_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.record_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppMiddleHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppMiddleHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppFreshHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppFreshHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.app_record_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.app_record_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.CoverHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.CoverHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.MassHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.MassHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.PrefixHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.PrefixHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.lor_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.lor_of_hops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppCoverHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppCoverHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppMassHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppMassHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppPrefixHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppPrefixHyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.app_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.app_of_hops
