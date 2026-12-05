-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceOpenings

/-! Each actual configured logged callback contributes exactly its own physical opening. The deterministic ordinal lookup retains old receipts and selects the new prestate before the source operation, including rejected and failed operations. -/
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

/-- The complete actual callback appends one exact physical source opening and no other opening. -/
theorem callback_openings (query : Spec.Domain) (before : Base) (result : Spec.Range query × Base)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before)) :
    openings result.2.2 = openings before.2 ++
      [⟨query, RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before)⟩] := by
  let call : RegistrationNativeStageTrace.Call Spec Base := ⟨query, before, result.1, result.2⟩
  obtain ⟨middle, tape⟩ := RegistrationNativePlatformPublicAdapterLoggedCallbackSpan.block
    configuration created credential call called
  change result.2.2 = before.2 ++ RegistrationNativePlatformPublicAdapterLoggedCallbackSpan.opened configuration created credential call ::
    (middle.map Event.stage ++ [RegistrationNativePlatformPublicAdapterLoggedCallbackSpan.closed configuration created credential call]) at tape
  rw [tape, openings_append]
  change openings before.2 ++ (⟨query, _⟩ :: openings
    (middle.map Event.stage ++ [RegistrationNativePlatformPublicAdapterLoggedCallbackSpan.closed configuration created credential call])) = _
  rw [openings_append, openings_stages]
  rfl

/-- The source ordinal before a callback selects exactly that callback's complete actual physical prestate. -/
theorem callback_opening (query : Spec.Domain) (before : Base) (result : Spec.Range query × Base)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before)) :
    openingAt (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.2).position result.2.2 =
      some ⟨query, RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before)⟩ := by
  rw [clock_length]
  unfold openingAt
  rw [callback_openings configuration created credential query before result called]
  simp

/-- Every later actual callback preserves each earlier selected query/prestate receipt. -/
theorem callback_retained (query : Spec.Domain) (before : Base) (result : Spec.Range query × Base)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before))
    (ordinal : Nat) (receipt : Opening n KemSK R P) (found : openingAt ordinal before.2 = some receipt) :
    openingAt ordinal result.2.2 = some receipt := by
  have below : ordinal < (openings before.2).length := (List.getElem?_eq_some_iff.mp found).1
  unfold openingAt
  rw [callback_openings configuration created credential query before result called, List.getElem?_append_left below]
  exact found

/-- Arbitrary actual callback paths preserve an already selected physical opening without re-identifying it by key bytes. -/
theorem path_retained {before after : Base}
    {calls : List (RegistrationNativeStageTrace.Call Spec Base)}
    (actual : RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) before calls after)
    (ordinal : Nat) (receipt : Opening n KemSK R P) (found : openingAt ordinal before.2 = some receipt) :
    openingAt ordinal after.2 = some receipt := by
  induction actual with
  | nil => exact found
  | cons call called _rest _last _following ih =>
    exact ih (callback_retained configuration created credential call.query call.before (call.reply, call.after) called ordinal receipt found)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_openings

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.path_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.path_retained
