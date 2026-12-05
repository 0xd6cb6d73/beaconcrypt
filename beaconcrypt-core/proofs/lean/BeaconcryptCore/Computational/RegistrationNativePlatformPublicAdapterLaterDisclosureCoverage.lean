-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary

/-! Coverage, mass and signature origin for the archival later-disclosure LR and APP events. All statements are about the actual archival game of `LaterDisclosureEvents`: the initialized current source run, the classical archive and the adaptive post client, with the LR filter, LR guess and APP claim reading the pair (first-phase value, post output).

Coverage splits every broad LR hit of a run into a canonical target observer hit of the same run, or a residual hit. The residual is the first-phase event `CoverageOrdinary.residual`: some post output makes the broad event true while no canonical target observer holds. Since it ignores the post output, `FirstPhase.ordinary_event` transports it to the original ordinary initialized job, where `CoverageOrdinary.original_residual` charges it to the existing signature-origin loss through the ordinary changed-prekey split and reduction. The origin term is therefore exactly the existing `FullOutputSecurity.originLoss` (with slot count `budget.create`), charged once for both centered directions. Mass states that the canonical target shares are disjoint inside the broad event of the same archival run: on every supported archival outcome the secrecy ledger is consistent (`FirstPhase.outcome_consistent`), so the canonical selector `LorCoverage.select` picks exactly the observed target (`LorCoverage.selected_iff`) and every observed target lies in the broad event (`LorCoverage.share_broad`).

The APP analogues use the claimed fresh-message event, the good selected target shares and the selector events: the APP residual is charged in the same way through `OrdinaryWeightedCoverage.outcome_split`, and the selector events of one archival run are disjoint by the functional public selector `CanonicalSelector.chooseLedger`, so their total probability is at most one. The theorems `cover_hyp`, `mass_hyp`, `app_cover_hyp` and `app_mass_hyp` discharge the skeleton hypotheses `CoverHyp`, `MassHyp`, `AppCoverHyp` and `AppMassHyp` of `LaterDisclosureSkeleton`. The premises are the two source-closure facts `objects` and `allocation` of every public-adapter endpoint, the public interface bound `bounded` and the short-signature rejection `shortRejects`; mass and selector mass need only `objects` and `allocation`, respectively nothing. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase (firstDecision outcome game_probability)
open RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary (residual appResidual)

variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (bounded : ∀ publication,
  RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
variable (previous : P)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)
variable (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
  bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "compiled" => fun publication => RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first publication)
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "rawAllocation" => RegistrationNativePlatformConcreteSource.rawAllocation configuration.reserveFrame
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "game" => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game configuration identityIndex serverKeyId rng bounds first second budget previous
local notation "joint" => outcome configuration identityIndex serverKeyId rng bounds first second budget previous
local notation "originTerm" => RegistrationNativePlatformPublicAdapterFullOutputSecurity.originLoss configuration identityIndex
  serverKeyId bounds first budget previous edFallback ordinaryFallback

section Lor
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "broadOf" => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad configuration identityIndex
  serverKeyId rng bounds first second budget previous filter guess
local notation "shareOf" => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorShare configuration identityIndex
  serverKeyId rng bounds first second budget previous filter guess

include objects allocation bounded shortRejects in
/-- The first-phase LR residual of the archival game is charged by the existing signature-origin loss. -/
theorem residual_le_origin (winning : Bool) :
    𝒟[game (firstDecision (residual setup.source.crypto canonical serverKeyId budget filter guess winning))] {true} ≤
      originTerm := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.ordinary_event configuration objects allocation]
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.original_residual (n := cap) setup checks route
    configuration.agreement.representation configuration.keyView configuration.sealFailure rawAllocation
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased helper
    configuration.reservePackets source (pure true) identityIndex serverKeyId bounds compiled previous budget filter guess
    (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile_bound _ budget _ (bounded publication))
    shortRejects winning budget.create (Nat.le_succ _) edFallback ordinaryFallback

/-- Broad LR hits of an archival run are residual hits or canonical target observer hits of the same run. -/
theorem broad_le_residual (winning : Bool) :
    𝒟[broadOf winning] {true} ≤
      𝒟[game (firstDecision (residual setup.source.crypto canonical serverKeyId budget filter guess winning))] {true} +
        ∑ target : Target budget, 𝒟[shareOf target winning] {true} := by
  classical
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorShare, game_probability]
  calc
    _ ≤ Pr{let result ← joint}[
        result.any (fun run => firstDecision (residual setup.source.crypto canonical serverKeyId budget filter guess winning)
          run.1 run.2.1 run.2.2) = true ∨
        ∃ target : Target budget, result.any (fun run => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift
          (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target winning)
          run.1 run.2.1 run.2.2) = true] := by
      apply prEvent_mono_of_support
      rintro (_ | ⟨publication, result, output⟩) _supported hit
      · simp only [Option.any_none, Bool.false_eq_true] at hit
      · cases result with
        | ok value =>
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift, firstDecision,
            RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstResult] at hit ⊢
          exact RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.broad_split setup.source.crypto canonical
            serverKeyId budget filter guess winning value.1 output value.2 hit
        | fail error =>
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift, Bool.false_eq_true] at hit
        | div =>
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift, Bool.false_eq_true] at hit
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

include objects allocation bounded shortRejects in
/-- Coverage: each broad archival LR event is at most the signature-origin loss plus the sum of its canonical target shares. -/
theorem cover (winning : Bool) :
    𝒟[broadOf winning] {true} ≤ originTerm + ∑ target : Target budget, 𝒟[shareOf target winning] {true} :=
  (broad_le_residual configuration identityIndex serverKeyId rng bounds first second budget previous filter guess winning).trans
    (add_le_add (residual_le_origin configuration objects allocation identityIndex serverKeyId rng bounds first second budget bounded
      previous edFallback ordinaryFallback shortRejects filter guess winning) le_rfl)

include objects allocation in
/-- Mass: the canonical target shares of one archival run are disjoint inside its broad LR event. -/
theorem mass (winning : Bool) :
    ∑ target : Target budget, 𝒟[shareOf target winning] {true} ≤ 𝒟[broadOf winning] {true} := by
  classical
  let chosen := fun result : Option (RegistrationNativeExperiment.Public × RustM (Value × RegistrationNativeLedger.State) × Out) =>
    result.bind fun run => match run.2.1 with
      | .ok value => RegistrationNativeLorCoverage.select setup.source.crypto canonical serverKeyId budget filter guess winning
          ((value.1, run.2.2), value.2)
      | .fail _ => none
      | .div => none
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorShare, game_probability]
  calc
    _ = ∑ target : Target budget, Pr{let result ← joint}[chosen result = some target] := by
      apply Finset.sum_congr rfl
      intro target _member
      apply prEvent_congr_of_support
      rintro (_ | ⟨publication, result, output⟩) supported
      · simp only [Option.any_none, Bool.false_eq_true, chosen, Option.bind_none, reduceCtorEq]
      · cases result with
        | ok value =>
          have consistent := RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.outcome_consistent configuration objects
            allocation identityIndex serverKeyId rng bounds first second budget previous publication value output supported
          simp only [Option.any_some, chosen, Option.bind_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift]
          exact (RegistrationNativeLorCoverage.selected_iff setup.source.crypto canonical serverKeyId budget filter guess winning
            ((value.1, output), value.2) consistent target).symm
        | fail error =>
          simp only [Option.any_some, chosen, Option.bind_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift,
            Bool.false_eq_true, reduceCtorEq]
        | div =>
          simp only [Option.any_some, chosen, Option.bind_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift,
            Bool.false_eq_true, reduceCtorEq]
    _ = Pr{let result ← joint}[(chosen result).isSome] := (prEvent_isSome_eq_sum _ chosen).symm
    _ ≤ _ := by
      apply prEvent_mono_of_support
      rintro (_ | ⟨publication, result, output⟩) supported selected
      · simp only [chosen, Option.bind_none, Option.isSome_none, Bool.false_eq_true] at selected
      · cases result with
        | ok value =>
          have consistent := RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.outcome_consistent configuration objects
            allocation identityIndex serverKeyId rng bounds first second budget previous publication value output supported
          obtain ⟨target, picked⟩ := Option.isSome_iff_exists.mp selected
          have observed := (RegistrationNativeLorCoverage.selected_iff setup.source.crypto canonical serverKeyId budget filter guess
            winning ((value.1, output), value.2) consistent target).mp picked
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift]
          exact RegistrationNativeLorCoverage.share_broad setup.source.crypto canonical serverKeyId budget filter guess winning _
            target observed
        | fail error =>
          simp only [chosen, Option.bind_some, Option.isSome_none, Bool.false_eq_true] at selected
        | div =>
          simp only [chosen, Option.bind_some, Option.isSome_none, Bool.false_eq_true] at selected

include objects allocation bounded shortRejects in
/-- `CoverHyp` of the skeleton, discharged. -/
theorem cover_hyp :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.CoverHyp setup serverKeyId bounds budget configuration
      identityIndex rng first second previous edFallback ordinaryFallback filter guess :=
  cover configuration objects allocation identityIndex serverKeyId rng bounds first second budget bounded previous edFallback
    ordinaryFallback shortRejects filter guess

include objects allocation in
/-- `MassHyp` of the skeleton, discharged. -/
theorem mass_hyp :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.MassHyp setup serverKeyId bounds budget configuration
      identityIndex rng first second previous filter guess :=
  mass configuration objects allocation identityIndex serverKeyId rng bounds first second budget previous filter guess
end Lor

section App
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
local notation "appBroadOf" => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appBroad configuration identityIndex
  serverKeyId rng bounds first second budget previous claim
local notation "appShareOf" => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appShare configuration identityIndex
  serverKeyId rng bounds first second budget previous claim

include objects allocation bounded shortRejects in
/-- The first-phase APP residual of the archival game is charged by the existing signature-origin loss. -/
theorem app_residual_le_origin :
    𝒟[game (firstDecision (appResidual setup.source.crypto canonical serverKeyId budget claim))] {true} ≤ originTerm := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.ordinary_event configuration objects allocation]
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.original_app_residual (n := cap) setup checks route
    configuration.agreement.representation configuration.keyView configuration.sealFailure rawAllocation
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased helper
    configuration.reservePackets source (pure true) identityIndex serverKeyId bounds compiled previous budget claim
    (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile_bound _ budget _ (bounded publication))
    shortRejects budget.create (Nat.le_succ _) edFallback ordinaryFallback

/-- Claimed fresh-message hits of an archival run are APP residual hits or good selected target hits of the same run. -/
theorem app_broad_le_residual :
    𝒟[appBroadOf] {true} ≤
      𝒟[game (firstDecision (appResidual setup.source.crypto canonical serverKeyId budget claim))] {true} +
        ∑ target : Target budget, 𝒟[appShareOf target true] {true} := by
  classical
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appBroad,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appShare, ↓reduceIte, game_probability]
  calc
    _ ≤ Pr{let result ← joint}[
        result.any (fun run => firstDecision (appResidual setup.source.crypto canonical serverKeyId budget claim)
          run.1 run.2.1 run.2.2) = true ∨
        ∃ target : Target budget, result.any (fun run => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift
          (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target)
          run.1 run.2.1 run.2.2) = true] := by
      apply prEvent_mono_of_support
      rintro (_ | ⟨publication, result, output⟩) _supported hit
      · simp only [Option.any_none, Bool.false_eq_true] at hit
      · cases result with
        | ok value =>
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift, firstDecision,
            RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstResult] at hit ⊢
          exact RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.app_split setup.source.crypto canonical
            serverKeyId budget claim value.1 output value.2 hit
        | fail error =>
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift, Bool.false_eq_true] at hit
        | div =>
          simp only [Option.any_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift, Bool.false_eq_true] at hit
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

include objects allocation bounded shortRejects in
/-- APP coverage: the archival claimed fresh-message event is at most the signature-origin loss plus the sum of the per-target winning events. -/
theorem app_cover :
    𝒟[appBroadOf] {true} ≤ originTerm + ∑ target : Target budget, 𝒟[appShareOf target true] {true} :=
  (app_broad_le_residual configuration identityIndex serverKeyId rng bounds first second budget previous claim).trans
    (add_le_add (app_residual_le_origin configuration objects allocation identityIndex serverKeyId rng bounds first second budget
      bounded previous edFallback ordinaryFallback shortRejects claim) le_rfl)

/-- APP selector mass: the per-target selector events of one archival run are disjoint. -/
theorem app_mass : ∑ target : Target budget, 𝒟[appShareOf target false] {true} ≤ 1 := by
  classical
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appShare, Bool.false_eq_true, ↓reduceIte,
    game_probability]
  refine le_trans (le_of_eq ?_) (sum_prEvent_eq_some_le_one joint fun result => result.bind fun run => match run.2.1 with
    | .ok value => RegistrationNativeCanonicalSelector.chooseLedger setup.source.crypto canonical serverKeyId budget
        ((claim (value.1, run.2.2)).map Prod.fst) value.2
    | .fail _ => none
    | .div => none)
  apply Finset.sum_congr rfl
  intro target _member
  apply prEvent_congr
  rintro (_ | ⟨publication, result, output⟩)
  · simp only [Option.any_none, Bool.false_eq_true, Option.bind_none, reduceCtorEq]
  · cases result with
    | ok value =>
      simp only [Option.any_some, Option.bind_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift,
        RegistrationNativeCanonicalSelector.selected, decide_eq_true_eq]
    | fail error =>
      simp only [Option.any_some, Option.bind_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift,
        Bool.false_eq_true, reduceCtorEq]
    | div =>
      simp only [Option.any_some, Option.bind_some, RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift,
        Bool.false_eq_true, reduceCtorEq]

include objects allocation bounded shortRejects in
/-- `AppCoverHyp` of the skeleton, discharged. -/
theorem app_cover_hyp :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppCoverHyp setup serverKeyId bounds budget configuration
      identityIndex rng first second previous edFallback ordinaryFallback claim :=
  app_cover configuration objects allocation identityIndex serverKeyId rng bounds first second budget bounded previous edFallback
    ordinaryFallback shortRejects claim

/-- `AppMassHyp` of the skeleton, discharged. -/
theorem app_mass_hyp :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppMassHyp setup serverKeyId bounds budget configuration
      identityIndex rng first second previous claim :=
  app_mass configuration identityIndex serverKeyId rng bounds first second budget previous claim
end App

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.residual_le_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.residual_le_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.broad_le_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.broad_le_residual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.mass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.cover_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.cover_hyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.mass_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.mass_hyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_residual_le_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_residual_le_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_broad_le_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_broad_le_residual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_mass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_cover_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_cover_hyp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_mass_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_mass_hyp
