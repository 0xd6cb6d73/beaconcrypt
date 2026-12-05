-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryEventComposition

/-! First-phase marginal of the archival later-disclosure game. The archival game runs the actual initialized current source once, discloses the normalized classical archive and then runs an adaptive post client on the terminal public services. A decision that reads only the first-phase result and secrecy ledger has exactly the distribution of the canonical public-adapter profile, because the post phase is a lossless oracle computation whose output is discarded. Through the existing public-adapter and extracted source transports, the same decision has exactly the distribution of the original ordinary initialized job, so the original support facts apply. In particular the secrecy ledger is consistent with probability one on the archival game. The joint outcome of the archival run (publication, first-phase result and post output) is exposed so that later coverage arguments can apply support-level union bounds to decisions that read the post output. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)

/-- A first-phase event on the source result: failure and divergence are `false`, as in the canonical observer. -/
def firstResult {Value : Type} (event : Value × RegistrationNativeLedger.State → Bool)
    (result : RustM (Value × RegistrationNativeLedger.State)) : Bool :=
  match result with
  | .ok value => event value
  | .fail _ => false
  | .div => false

/-- An archival decision that ignores the publication and the post output. -/
def firstDecision {Value Out : Type} (event : Value × RegistrationNativeLedger.State → Bool)
    (_publication : RegistrationNativeExperiment.Public) (result : RustM (Value × RegistrationNativeLedger.State))
    (_output : Out) : Bool :=
  firstResult event result

/-- The decision is literally the match form used in the work-package statement. -/
theorem firstDecision_eq {Value Out : Type} (event : Value × RegistrationNativeLedger.State → Bool) :
    (firstDecision event : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool) =
      fun _ result _ => match result with
        | .ok value => event value
        | _ => false := by
  funext publication result output
  cases result <;> rfl

/-- Lifting a pair event that ignores the post output gives the first-phase decision. -/
theorem lift_first {Value Out : Type} (event : Value × RegistrationNativeLedger.State → Bool) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift (Value := Value) (Out := Out)
      (fun result => event (result.1.1, result.2)) = firstDecision event := by
  funext publication result output
  cases result <;> rfl

open Classical in
/-- The secrecy ledger disagrees with the erased transcript. -/
noncomputable def inconsistent {Value : Type} (result : Value × RegistrationNativeLedger.State) : Bool :=
  !decide (RegistrationNativeLedger.Consistent result.2)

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
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "compiled" => fun publication => RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first publication)
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "rawAllocation" => RegistrationNativePlatformConcreteSource.rawAllocation configuration.reserveFrame
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "game" => RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game configuration identityIndex serverKeyId rng bounds first second budget previous
local notation "original" => RegistrationNativePlatformOrdinaryEventComposition.original (n := cap) setup checks route
  configuration.agreement.representation configuration.keyView configuration.sealFailure rawAllocation
  configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased helper configuration.reservePackets
  source (pure true) identityIndex serverKeyId bounds compiled previous

/-- The joint outcome of one archival run: the publication, the first-phase result with its secrecy ledger, and the post output. A refused startup is `none`. -/
noncomputable def outcome :
    ProbComp (Option (RegistrationNativeExperiment.Public × RustM (Value × RegistrationNativeLedger.State) × Out)) := do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := cap)
    setup configuration.generator configuration.view previous identityIndex serverKeyId rng
  match packet.val.1.ready with
  | none => pure none
  | some ready =>
    let initial := RegistrationNativePlatformPublicAdapterExecution.initial packet.val.2 ready previous
    let output ← RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created)
        (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds PqxdhDeploymentInterface.Mode.P
          first ready.initial.public)) initial
    let post ← RegistrationNativePlatformPublicAdapterArchivalExecution.continueWith configuration ready.initial.created
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects initial) output (second ready.initial.public)
    pure (some (ready.initial.public, Prod.fst <$> output.1, post.1))

/-- Every archival decision is a Boolean function of the joint outcome of the same run. -/
theorem game_outcome
    (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool) :
    game decision =
      (fun result => result.any fun joint => decision joint.1 joint.2.1 joint.2.2) <$>
        outcome configuration identityIndex serverKeyId rng bounds first second budget previous := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game_source]
  unfold RegistrationNativePlatformPublicAdapterArchivalExecution.game outcome
  simp only [StateT.run, map_bind]
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready =>
    simp only [map_bind, map_pure]
    rfl

/-- Archival event probabilities are joint-outcome event probabilities. -/
theorem game_probability
    (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool) :
    𝒟[game decision] {true} =
      Pr{let result ← outcome configuration identityIndex serverKeyId rng bounds first second budget previous}[
        result.any (fun joint => decision joint.1 joint.2.1 joint.2.2) = true] := by
  rw [game_outcome, ← prEvent_eq_evalDist_singleton _ true, prEvent_map]

/-- Decisions that ignore the post output give the archival game exactly the distribution of the canonical public-adapter profile: the adaptive post client is a lossless computation whose result is discarded. -/
theorem game_marginal (event : Value × RegistrationNativeLedger.State → Bool) :
    𝒟[game (firstDecision event)] =
      𝒟[Prod.fst <$> (RegistrationNativePlatformPublicAdapterExecution.profile (n := cap) configuration identityIndex serverKeyId
        rng bounds PqxdhDeploymentInterface.Mode.P first (fun _ value _ => event value)).run previous] := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game_source]
  unfold RegistrationNativePlatformPublicAdapterArchivalExecution.game RegistrationNativePlatformPublicAdapterExecution.profile
  simp only [StateT.run, map_bind]
  apply evalDist_bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready =>
    simp only [map_bind, map_pure, Functor.map_map, firstDecision]
    rw [map_eq_bind_pure_comp]
    apply evalDist_bind_congr
    intro output
    rw [OracleComp.evalDist_bind_const]
    rcases output with ⟨result, rest⟩
    cases result <;> rfl

include objects allocation in
/-- The same first-phase decision has exactly the distribution of the original ordinary initialized job, through the existing public-adapter and extracted source transports. -/
theorem ordinary_event (event : Value × RegistrationNativeLedger.State → Bool) :
    𝒟[game (firstDecision event)] = 𝒟[original event] := by
  rw [game_marginal]
  have adapter := RegistrationNativePlatformPublicAdapterSecurity.profile_event (n := cap) configuration objects allocation
    identityIndex serverKeyId rng bounds PqxdhDeploymentInterface.Mode.P first event
  have extracted := RegistrationNativePlatformExtractedExperiment.profile_source (n := cap) setup checks
    RegistrationNativePlatformConcreteSource.wire route configuration.agreement.representation source (pure true) identityIndex serverKeyId
    configuration.keyView configuration.sealFailure rawAllocation configuration.reserveRegistration configuration.reservePeer
    configuration.reserveFrame configuration.erased helper (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    bounds PqxdhDeploymentInterface.Mode.P compiled (fun result => event (result.1, result.2.1))
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional
  rw [adapter, extracted]
  rfl

include objects allocation in
/-- On the archival game the secrecy ledger is consistent with probability one. -/
theorem consistent_ae : 𝒟[game (firstDecision inconsistent)] {true} = 0 := by
  rw [ordinary_event configuration objects allocation]
  unfold RegistrationNativePlatformOrdinaryEventComposition.original
  rw [← prEvent_eq_evalDist_singleton _ true, prEvent_map,
    RegistrationNativePlatformOrdinaryStartupTargets.profile_probability]
  apply prEvent_eq_zero_of_forall_mem_support
  intro result supported
  cases result with
  | none => simp
  | some actual =>
    have consistent := RegistrationNativePlatformOrdinaryLorCoverage.outcome_consistent setup checks route
      configuration.agreement.representation configuration.keyView configuration.sealFailure rawAllocation
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased helper
      configuration.reservePackets source (pure true) identityIndex serverKeyId bounds compiled previous actual supported
    simp [inconsistent, consistent]

include objects allocation in
/-- Support form: every supported archival outcome with a successful first phase has a consistent secrecy ledger. -/
theorem outcome_consistent (publication : RegistrationNativeExperiment.Public) (value : Value × RegistrationNativeLedger.State)
    (output : Out)
    (supported : some (publication, (.ok value : RustM (Value × RegistrationNativeLedger.State)), output) ∈
      support (outcome configuration identityIndex serverKeyId rng bounds first second budget previous)) :
    RegistrationNativeLedger.Consistent value.2 := by
  have zero := consistent_ae configuration objects allocation identityIndex serverKeyId rng bounds first second budget previous
  rw [game_probability, prEvent_eq_zero_iff] at zero
  have excluded := zero _ supported
  by_contra broken
  exact excluded (by simp [firstDecision, firstResult, inconsistent, broken])

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstResult' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.lift_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.lift_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.inconsistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.inconsistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.outcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_outcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_probability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_marginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_marginal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.ordinary_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.ordinary_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.consistent_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.consistent_ae

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.outcome_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.outcome_consistent
