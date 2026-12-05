-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryEventComposition

/-! Ordinary-side origin bound for the residual of the archival later-disclosure coverage. In the archival game the LR filter, the LR guess and the APP claim may read the post-phase output, while the canonical target split of the original ordinary job only knows the first-phase value. For each fixed post output `output`, the pair events are first-phase events with the sections `sectionFilter filter output`, `sectionGuess guess output` and `sectionClaim claim output`; these agree with the pair events by definition (`broad_section`, `observer_section`, `win_section`, `good_section`). The residual of a broad LR hit is the first-phase event `residual`: some post output makes the broad event true while no canonical target observer holds. Its APP analogue `appResidual` asks for a claimed fresh hit with no good selected target. Both are pure functions of the first-phase value and secrecy ledger.

On the original ordinary initialized job, a residual run is a broad hit (at the witness output) that the existing ordinary split `OrdinaryLorCoverage.outcome_split` (respectively `OrdinaryWeightedCoverage.outcome_split`) cannot attribute to a canonical target, so it is a changed-prekey run. The existing reduction `IdentityChangedBound.changed_prekey_bound` therefore bounds both residual probabilities by the existing ordinary signature-origin loss `OrdinaryEventComposition.originLoss`. The premises are the ordinary interface bound of the adversary, the short-signature rejection of the verifier and the slot room `budget.create ≤ count + 1`, exactly those of `OrdinaryEventComposition.lor_centered_of_targets`. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary
open BeaconcryptCore.Refinement
open PqxdhDeploymentInterface (Budget FreshBounds)

section Residual
variable {Value Out : Type}
variable (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64) (budget : Budget)

/-- The first-phase section of a pair filter at a fixed post output. -/
def sectionFilter (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (output : Out) :
    RegistrationNativeLorEvents.Filter Value :=
  fun view => filter ((view.1, output), view.2)

/-- The first-phase section of a pair guess at a fixed post output. -/
def sectionGuess (guess : Value × Out → Bool) (output : Out) : Value → Bool :=
  fun value => guess (value, output)

/-- The first-phase section of a pair APP claim at a fixed post output. -/
def sectionClaim (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (output : Out) : Value → Option (Nat × Pqxdh.Bytes) :=
  fun value => claim (value, output)

open Classical in
/-- The LR residual: some post output makes the broad event true while no canonical target observer holds. -/
noncomputable def residual (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (winning : Bool) (result : Value × RegistrationNativeLedger.State) : Bool :=
  decide (∃ output : Out,
    RegistrationNativeLorCoverage.broad crypto wire serverKeyId budget filter guess winning ((result.1, output), result.2) = true ∧
      ∀ target : Fin budget.accept × Fin budget.capacity,
        RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning
          ((result.1, output), result.2) = false)

open Classical in
/-- The APP residual: some post output makes the claimed fresh-message event true while no target is good and selected. -/
noncomputable def appResidual (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
    (result : Value × RegistrationNativeLedger.State) : Bool :=
  decide (∃ output : Out,
    RegistrationNativeEvents.CEAppWin crypto wire serverKeyId budget claim ((result.1, output), (result.2, ())) ∧
      ∀ target : Fin budget.accept × Fin budget.capacity,
        ¬ RegistrationNativeCanonicalCoverage.GoodSelectedAt crypto wire serverKeyId budget claim target
          ((result.1, output), (result.2, ())))

/-- The broad LR event of a section is the broad pair event. -/
theorem broad_section (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (winning : Bool) (output : Out) (value : Value) (ledger : RegistrationNativeLedger.State) :
    RegistrationNativeLorCoverage.broad crypto wire serverKeyId budget (sectionFilter filter output) (sectionGuess guess output)
        winning (value, ledger) =
      RegistrationNativeLorCoverage.broad crypto wire serverKeyId budget filter guess winning ((value, output), ledger) := rfl

/-- The canonical target observer of a section is the pair observer. -/
theorem observer_section (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) (output : Out) (value : Value)
    (ledger : RegistrationNativeLedger.State) :
    RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget (sectionFilter filter output)
        (sectionGuess guess output) target winning (value, ledger) =
      RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning
        ((value, output), ledger) := rfl

/-- The APP win of a section, at any native state, is the pair APP win. -/
theorem win_section {NativeState : Type} (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (output : Out) (value : Value)
    (ledger : RegistrationNativeLedger.State) (native : NativeState) :
    RegistrationNativeEvents.CEAppWin crypto wire serverKeyId budget (sectionClaim claim output) (value, (ledger, native)) ↔
      RegistrationNativeEvents.CEAppWin crypto wire serverKeyId budget claim ((value, output), (ledger, ())) := Iff.rfl

/-- The good selected target of a section, at any native state, is the pair good selected target. -/
theorem good_section {NativeState : Type} (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
    (target : Fin budget.accept × Fin budget.capacity) (output : Out) (value : Value)
    (ledger : RegistrationNativeLedger.State) (native : NativeState) :
    RegistrationNativeCanonicalCoverage.GoodSelectedAt crypto wire serverKeyId budget (sectionClaim claim output) target
        (value, (ledger, native)) ↔
      RegistrationNativeCanonicalCoverage.GoodSelectedAt crypto wire serverKeyId budget claim target
        ((value, output), (ledger, ())) := Iff.rfl

/-- Pointwise LR cover: a broad pair hit is a residual hit or a canonical target observer hit. -/
theorem broad_split (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (winning : Bool) (value : Value) (output : Out) (ledger : RegistrationNativeLedger.State)
    (hit : RegistrationNativeLorCoverage.broad crypto wire serverKeyId budget filter guess winning ((value, output), ledger) = true) :
    residual crypto wire serverKeyId budget filter guess winning (value, ledger) = true ∨
      ∃ target : Fin budget.accept × Fin budget.capacity,
        RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning
          ((value, output), ledger) = true := by
  classical
  by_cases observed : ∃ target : Fin budget.accept × Fin budget.capacity,
      RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning
        ((value, output), ledger) = true
  · exact Or.inr observed
  · refine Or.inl ?_
    simp only [residual, decide_eq_true_eq]
    exact ⟨output, hit, fun target => Bool.eq_false_iff.mpr fun hit => observed ⟨target, hit⟩⟩

/-- Pointwise APP cover: a claimed fresh pair hit is an APP residual hit or a good selected target hit. -/
theorem app_split (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (value : Value) (output : Out)
    (ledger : RegistrationNativeLedger.State)
    (hit : RegistrationNativeEvents.ceAppEvent crypto wire serverKeyId budget claim ((value, output), (ledger, ())) = true) :
    appResidual crypto wire serverKeyId budget claim (value, ledger) = true ∨
      ∃ target : Fin budget.accept × Fin budget.capacity,
        RegistrationNativeCanonicalCoverage.decision crypto wire serverKeyId budget claim target ((value, output), ledger) = true := by
  classical
  by_cases good : ∃ target : Fin budget.accept × Fin budget.capacity,
      RegistrationNativeCanonicalCoverage.GoodSelectedAt crypto wire serverKeyId budget claim target ((value, output), (ledger, ()))
  · obtain ⟨target, selected⟩ := good
    exact Or.inr ⟨target, decide_eq_true selected⟩
  · refine Or.inl ?_
    simp only [appResidual, decide_eq_true_eq]
    exact ⟨output, of_decide_eq_true hit, fun target selected => good ⟨target, selected⟩⟩
end Residual

variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable {A Out : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
variable (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (bounds : FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec .P) A) (previous : Platform)
local notation "original" => RegistrationNativePlatformOrdinaryEventComposition.original (n := n) setup checks route representation
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets source ensureInit identityIndex
  serverKeyId bounds adversary previous
local notation "originTerm" => RegistrationNativePlatformOrdinaryEventComposition.originLoss (n := n) setup checks route representation
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets source ensureInit identityIndex
  serverKeyId bounds adversary previous

/-- On the original ordinary job the LR residual is charged by the ordinary signature-origin loss. -/
theorem original_residual (budget : Budget) (filter : RegistrationNativeLorEvents.Filter (A × Out)) (guess : A × Out → Bool)
    (bounded : ∀ publicInput, RegistrationNativeInterface.Respects budget (adversary publicInput))
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (winning : Bool) (count : Nat) (room : budget.create ≤ count + 1)
    (fallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery) :
    𝒟[original (residual setup.source.crypto canonical serverKeyId budget filter guess winning)] {true} ≤
      originTerm count fallback ordinaryFallback := by
  classical
  have changed := RegistrationNativePlatformIdentityChangedBound.changed_prekey_bound (n := n) setup checks wire route representation view
    failure allocation reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId
    bounds .P adversary previous budget bounded count room fallback ordinaryFallback
  unfold RegistrationNativePlatformOrdinaryEventComposition.original RegistrationNativePlatformOrdinaryEventComposition.originLoss
  rw [← prEvent_eq_evalDist_singleton _ true, prEvent_map]
  refine le_trans ?_ changed
  rw [RegistrationNativePlatformOrdinaryStartupTargets.profile_probability,
    RegistrationNativePlatformOrdinaryStartupTargets.profile_probability]
  apply prEvent_mono_of_support
  intro outcome supported hit
  cases outcome with
  | none => simp only [Option.any_none, Bool.false_eq_true] at hit
  | some actual =>
    simp only [Option.any_some] at hit ⊢
    simp only [residual, decide_eq_true_eq] at hit
    obtain ⟨output, broadHit, missed⟩ := hit
    rcases RegistrationNativePlatformOrdinaryLorCoverage.outcome_split setup checks route representation view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper reservePackets source ensureInit identityIndex serverKeyId bounds
        adversary previous budget (sectionFilter filter output) (sectionGuess guess output) bounded shortRejects winning actual
        supported broadHit with changed | ⟨target, observed⟩
    · exact decide_eq_true changed
    · exact absurd ((missed target).symm.trans observed) Bool.false_ne_true

/-- On the original ordinary job the APP residual is charged by the ordinary signature-origin loss. -/
theorem original_app_residual (budget : Budget) (claim : A × Out → Option (Nat × Pqxdh.Bytes))
    (bounded : ∀ publicInput, RegistrationNativeInterface.Respects budget (adversary publicInput))
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (count : Nat) (room : budget.create ≤ count + 1)
    (fallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery) :
    𝒟[original (appResidual setup.source.crypto canonical serverKeyId budget claim)] {true} ≤
      originTerm count fallback ordinaryFallback := by
  classical
  have changed := RegistrationNativePlatformIdentityChangedBound.changed_prekey_bound (n := n) setup checks wire route representation view
    failure allocation reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId
    bounds .P adversary previous budget bounded count room fallback ordinaryFallback
  unfold RegistrationNativePlatformOrdinaryEventComposition.original RegistrationNativePlatformOrdinaryEventComposition.originLoss
  rw [← prEvent_eq_evalDist_singleton _ true, prEvent_map]
  refine le_trans ?_ changed
  rw [RegistrationNativePlatformOrdinaryStartupTargets.profile_probability,
    RegistrationNativePlatformOrdinaryStartupTargets.profile_probability]
  apply prEvent_mono_of_support
  intro outcome supported hit
  cases outcome with
  | none => simp only [Option.any_none, Bool.false_eq_true] at hit
  | some actual =>
    simp only [Option.any_some] at hit ⊢
    simp only [appResidual, decide_eq_true_eq] at hit
    obtain ⟨output, won, missed⟩ := hit
    rcases RegistrationNativePlatformOrdinaryWeightedCoverage.outcome_split setup checks route representation view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper reservePackets source ensureInit identityIndex serverKeyId bounds
        adversary previous budget bounded shortRejects (sectionClaim claim output) actual supported won with changed | ⟨target, good⟩
    · exact decide_eq_true changed
    · exact absurd good (missed target)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.sectionFilter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.sectionFilter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.sectionGuess' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.sectionGuess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.sectionClaim' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.sectionClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.residual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.appResidual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.appResidual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.broad_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.broad_section

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.observer_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.observer_section

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.win_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.win_section

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.good_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.good_section

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.broad_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.broad_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.app_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.app_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.original_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.original_residual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.original_app_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverageOrdinary.original_app_residual
