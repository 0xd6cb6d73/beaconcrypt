-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceCallbacks

/-! The actual combined challenge/read clock selects the unique literal pre-Build physical opening and the same frozen source carrier. Every later callback and read retains that receipt, so its pool cannot be reconstructed from an unrelated compatible native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential


local notation "Initial" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.State (n := n) configuration created credential
local notation "ClockState" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State (n := n) configuration created credential
local notation "Clock" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- Private challenge selection, dispatch clock and frozen Base name the same actual physical Build opening. -/
def InitialLinked (before : Initial) (clock : Option Clock) : Prop :=
  (before.2.1.selected = none ∧ clock = none) ∨
    ∃ dispatch selected frozen payload,
      before.2.1.selected = some dispatch ∧ clock = some selected ∧ before.2.2 = some frozen ∧
      selected.session = dispatch.session ∧
      selected.sourceOrdinal = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan frozen.2).position ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects configuration created credential frozen ∧
      openingAt selected.sourceOrdinal before.1.2 = some ⟨.inl (.inr (.build selected.session (some payload))),
        RegistrationNativePlatformPublicAdapterSourceEvents.store
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential frozen)⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Keeping the frozen selection and earlier opening receipts transports the exact challenge linkage. -/
theorem linked_frame (before after : Initial) (clock : Option Clock)
    (prior : InitialLinked configuration created credential before clock)
    (selected : after.2.1.selected = before.2.1.selected) (frozen : after.2.2 = before.2.2)
    (kept : ∀ ordinal receipt, openingAt ordinal before.1.2 = some receipt → openingAt ordinal after.1.2 = some receipt) :
    InitialLinked configuration created credential after clock := by
  rcases prior with absent | ⟨dispatch, current, fixed, payload, selectedBefore, timed, stored, session, ordinal, objects, opened⟩
  · exact Or.inl ⟨selected.trans absent.1, absent.2⟩
  · exact Or.inr ⟨dispatch, current, fixed, payload, selected.trans selectedBefore, timed, frozen.trans stored,
      session, ordinal, objects, kept _ _ opened⟩

/-- Every actual ordinary callback preserves the already frozen physical Build opening. -/
theorem ordinary_linked (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Initial) (clock : Option Clock) (prior : InitialLinked configuration created credential before clock)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × Initial)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary
      configuration created credential query).run before)) : InitialLinked configuration created credential result.2 clock := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary, StateT.run, support_map] at called
  obtain ⟨actual, supported, rfl⟩ := called
  exact linked_frame configuration created credential before _ clock prior rfl rfl
    (callback_retained configuration created credential (.inl query) before.1 actual supported)

/-- The admitted challenge freezes its literal source prestate before the original Build, including every source failure branch. -/
theorem challenge_linked (bit : Bool) (session : Nat) (left right : Slice U8) (apiPosition : Nat)
    (before : Initial) (clock : Option Clock) (prior : InitialLinked configuration created credential before clock)
    (result : Option PqxdhServerRegistrationPublication.Response × Initial)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge
      configuration created credential bit session left right).run before)) :
    InitialLinked configuration created credential result.2
      (if !before.2.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then
        some ⟨apiPosition, (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.2).position,
          session, left.length⟩ else clock) := by
  by_cases admitted : !before.2.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge, StateT.run, ite_eq_left admitted,
      support_map] at called
    obtain ⟨actual, supported, rfl⟩ := called
    rw [ite_eq_left admitted]
    refine Or.inr ⟨⟨session, left, right, bit,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects configuration created credential before.1,
      before.2.1.transcript⟩, _, before.1, (if bit then right else left), rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact callback_opening configuration created credential _ before.1 actual supported
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge, StateT.run, ite_eq_right admitted,
      mem_support_pure_iff] at called
    cases called
    rw [ite_eq_right admitted]
    exact linked_frame configuration created credential before _ clock prior rfl rfl (fun _ _ found => found)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual pre-dispatch mark is the same admission test and literal source ordinal as the source challenge. -/
theorem nextClock_challenge (session : Nat) (left right : Slice U8) (before : ClockState) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.nextClock configuration created credential
      (.inl (.inr (.build session left right))) before =
    (if !before.1.1.2.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then
      some ⟨before.1.2.1.position,
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2).position, session, left.length⟩
      else before.2) := rfl

/-- Every actual combined query preserves the same physical challenge opening, frozen carrier and source clock. -/
theorem clock_query_linked (bit : Bool) (query : (Combined).Domain) (before : ClockState)
    (prior : InitialLinked configuration created credential before.1.1 before.2)
    (result : (Combined).Range query × ClockState)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
      configuration created credential bit query).run before)) :
    InitialLinked configuration created credential result.2.1.1 result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler, StateT.run, support_map] at called
  obtain ⟨readResult, readCalled, rfl⟩ := called
  cases query with
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler, mem_support_pure_iff] at readCalled
    cases readCalled
    exact prior
  | inl publicQuery =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler, StateT.run, support_map] at readCalled
    obtain ⟨initialResult, initialCalled, rfl⟩ := readCalled
    cases publicQuery with
    | inl ordinary => exact ordinary_linked configuration created credential ordinary before.1.1 before.2 prior initialResult initialCalled
    | inr selected =>
      cases selected with
      | build session left right =>
        rw [nextClock_challenge]
        exact challenge_linked configuration created credential bit session left right before.1.2.1.position before.1.1 before.2 prior initialResult initialCalled

/-- Arbitrary adaptive combined programs retain the same actual physical opening receipt selected at dispatch. -/
theorem clock_program_linked {Value : Type} (bit : Bool) (work : OracleComp Combined Value)
    (before : ClockState) (prior : InitialLinked configuration created credential before.1.1 before.2)
    (result : Value × ClockState)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
      configuration created credential bit) work).run before)) :
    InitialLinked configuration created credential result.2.1.1 result.2.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => InitialLinked configuration created credential current.1.1 current.2)
    (fun query current held actual supported => clock_query_linked configuration created credential bit query current held actual supported)
    work before prior result called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.InitialLinked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.InitialLinked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.linked_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.linked_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.ordinary_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.ordinary_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.challenge_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.challenge_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.nextClock_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.nextClock_challenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_query_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_query_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_program_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_program_linked
