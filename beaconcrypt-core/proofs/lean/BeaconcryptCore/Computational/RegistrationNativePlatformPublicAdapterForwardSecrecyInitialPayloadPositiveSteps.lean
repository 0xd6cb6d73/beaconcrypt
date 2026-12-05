-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceClock
/-! One query of the endpoint's maintained clock model, by kind (F-WP47b run analysis).

These are exact unfoldings of `LiveDisclosureInitialClockModel.handler` for an arbitrary configuration. A public registration command is one callback of the logged carrier: its reply is the projected callback reply, the private trace records it, the frozen carrier stays, the read history advances by one public position and the dispatch clock stays. A live read changes nothing except the read history, to which it appends the reply read from the current native state. An allowed challenge freezes the current carrier, records the dispatch with the current source objects and runs the original Build of the selected application on the logged carrier. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request tick note)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (recordOrdinary record dispatch)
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

local notation "ClockState" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State (n := n) configuration created credential
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "handler" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration created credential
local notation "logged" => RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) configuration created credential
local notation "objectsOf" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects configuration created credential

/-- A public registration command is one logged callback; the trace records it, the frozen carrier and the clock stay and the history advances by one public position. -/
theorem ordinary_step (bit : Bool) (command : RegistrationNativePlatformPublicAdapterInterface.Command) (before : ClockState)
    (result : (Combined).Range (.inl (.inl (.inr command))) × ClockState)
    (called : result ∈ support ((handler bit (.inl (.inl (.inr command)))).run before)) :
    ∃ actual, actual ∈ support ((logged (.inl (.inr command))).run before.1.1.1) ∧
      result = (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project (.inr command) actual.1,
        ((actual.2, recordOrdinary (.inr command) actual.1 (objectsOf actual.2) before.1.1.2.1, before.1.1.2.2),
          tick before.1.2.1, before.1.2.2 ++ []), before.2) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler, StateT.run, support_map,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary] at called
  obtain ⟨middle, ⟨initial, ⟨actual, supported, rfl⟩, rfl⟩, rfl⟩ := called
  exact ⟨actual, supported, by simp only [List.append_nil]; rfl⟩

/-- A live read returns the value read from the current native state and only appends it to the read history. -/
theorem read_step (bit : Bool) (request : Request) (before : ClockState)
    (result : (Combined).Range (.inr request) × ClockState)
    (called : result ∈ support ((handler bit (.inr request)).run before)) :
    result.1 = RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        before.1.1.1.1.1.1.1 ∧
      result.2.1.1 = before.1.1 ∧
      result.2.1.2.1 = note request (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        before.1.1.1.1.1.1.1) before.1.2.1 ∧
      result.2.2 = before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler, StateT.run, support_map,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler, support_pure] at called
  obtain ⟨middle, rfl, rfl⟩ := called
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An allowed challenge freezes the current carrier, records its dispatch and runs the original Build of the selected application. -/
theorem challenge_step (bit : Bool) (session : Nat) (left right : Slice U8) (before : ClockState)
    (allowedChallenge : !before.1.1.2.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : (Combined).Range (.inl (.inr (.build session left right))) × ClockState)
    (called : result ∈ support ((handler bit (.inl (.inr (.build session left right)))).run before)) :
    ∃ actual, actual ∈ support ((logged (.inl (.inr (.build session (some (if bit then right else left)))))).run before.1.1.1) ∧
      result.1 = actual.1 ∧ result.2.1.1.1 = actual.2 ∧
      result.2.1.1.2.1 = record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right actual.1)
        (objectsOf actual.2) (dispatch session left right bit (objectsOf before.1.1.1) before.1.1.2.1) ∧
      result.2.1.1.2.2 = some before.1.1.1 ∧
      result.2.1.2.1 = tick before.1.2.1 ∧
      result.2.2 = some ⟨before.1.2.1.position,
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2).position, session, left.length⟩ := by
  have clock := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.nextClock_challenge configuration created credential
    session left right before
  rw [ite_eq_left allowedChallenge] at clock
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler, StateT.run, support_map,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge, ite_eq_left allowedChallenge] at called
  obtain ⟨middle, ⟨initial, ⟨actual, supported, rfl⟩, rfl⟩, rfl⟩ := called
  exact ⟨actual, supported, rfl, rfl, rfl, rfl, rfl, clock⟩

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.read_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.challenge_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.challenge_step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps
