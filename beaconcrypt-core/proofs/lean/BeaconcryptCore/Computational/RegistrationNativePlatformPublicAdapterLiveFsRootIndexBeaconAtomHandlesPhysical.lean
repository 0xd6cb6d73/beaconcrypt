-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster
/-! Owner/KEM alignment (`KemTargetRoutingRoster.Aligned`: one pool row per retained Beacon owner, the owner at index `i` holds KEM creation `i`, and the generated-row ownership and scalar/prekey coherence of `RegistrationNativePlatformOwnerInvariants`) is kept by every actual configured live callback. The configured typed callback is rewritten to the ordinary native handler by the exact extracted-handler source equation (`RegistrationNativePlatformExtractedExperiment.handler_source`, instantiated from the configuration fields), where `KemTargetRoutingRoster.typed_aligned` applies; the raw decoder, the full low parser and the joint root/source callback of the live record model follow by support induction and the existing core marginal of the joint callback. No callback invariant or source correspondence is supplied by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster (Aligned)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

variable [PublicWrapperPlatform.CryptoOperations]
local notation "Logged" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

/-- The exact logged physical source keeps its derived actual owner/handle alignment. -/
theorem logged_handles (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Logged) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Logged)
    (prior : Aligned setup before.1.1.1.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before)) : Aligned setup result.2.1.1.1.1 := by
  have projected : (result.1, result.2.1.1.1) ∈ support ((fun actual => (actual.1, actual.2.1.1.1)) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal] at projected
  exact RegistrationNativePlatformPublicAdapterLiveFsStopAligned.core configuration created credential query
    before.1.1.1 (result.1, result.2.1.1.1) prior projected

/-- All actual low callbacks preserve the derived physical owner/handle invariant over an adaptive program. -/
theorem logged_program_handles {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : Logged) (result : Value × Logged) (prior : Aligned setup before.1.1.1.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential) work).run before)) : Aligned setup result.2.1.1.1.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Aligned setup current.1.1.1.1)
    (fun query current held actual called => logged_handles configuration created credential query current actual held called)
    work before prior result supported

local notation "Initial" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.State (n := n) configuration created credential

def InitialAligned (state : Initial) : Prop :=
  Aligned setup state.1.1.1.1.1 ∧
    ∀ frozen, state.2.2 = some frozen → Aligned setup frozen.1.1.1.1

/-- Ordinary and challenge calls preserve the actual current and frozen native owner handles. -/
theorem initial_query_handles (bit : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (before : Initial) (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Range query × Initial)
    (prior : InitialAligned configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler
      configuration created credential bit query).run before)) : InitialAligned configuration created credential result.2 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary, StateT.run] at supported
    obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
    cases same
    exact ⟨logged_handles configuration created credential (.inl query) before.1 actual prior.1 called, prior.2⟩
  | inr query =>
    cases query with
    | build session left right =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge, StateT.run] at supported
      by_cases admitted : !before.2.1.selected.isSome ∧
          RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
      · rw [ite_eq_left admitted] at supported
        obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
        cases same
        refine ⟨logged_handles configuration created credential _ before.1 actual prior.1 called, ?_⟩
        intro frozen found
        cases Option.some.inj found
        exact prior.1
      · rw [ite_eq_right admitted] at supported
        simp only [mem_support_pure_iff] at supported
        cases supported
        exact prior

local notation "ReadState" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.State (n := n) configuration created credential
local notation "ClockState" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State (n := n) configuration created credential
local notation "ReadSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- Actual reads retain both current and frozen owner/handle alignment. -/
theorem read_query_handles (bit : Bool) (query : (ReadSpec).Domain)
    (before : ReadState) (result : (ReadSpec).Range query × ReadState)
    (prior : InitialAligned configuration created credential before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler
      configuration created credential bit query).run before)) : InitialAligned configuration created credential result.2.1 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler, StateT.run] at supported
    obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
    cases same
    exact initial_query_handles configuration created credential bit query before.1 actual prior called
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- The actual clock annotation preserves current and frozen source owner handles. -/
theorem clock_query_handles (bit : Bool) (query : (ReadSpec).Domain)
    (before : ClockState) (result : (ReadSpec).Range query × ClockState)
    (prior : InitialAligned configuration created credential before.1.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
      configuration created credential bit query).run before)) : InitialAligned configuration created credential result.2.1.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler, StateT.run] at supported
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
  cases same
  exact read_query_handles configuration created credential bit query before.1 actual prior called

/-- Every supported combined initial/read execution retains current and frozen source owner/handle alignment. -/
theorem clock_program_handles {Value : Type} (bit : Bool) (work : OracleComp ReadSpec Value)
    (before : ClockState) (result : Value × ClockState)
    (prior : InitialAligned configuration created credential before.1.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
      configuration created credential bit) work).run before)) : InitialAligned configuration created credential result.2.1.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => InitialAligned configuration created credential current.1.1)
    (fun query current held actual called => clock_query_handles configuration created credential bit query current actual held called)
    work before prior result supported

omit primitives material platform ed [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [AdapterPublicOrdinaryPlatform.LookupOperations]
  [FrameDispatchFallback.Operations] originalGenerators originalCrypto [PublicWrapperPlatform.CryptoOperations] in
/-- The actual constructor's empty roster and pool establish owner alignment without another premise. -/
theorem empty_native_handles (state : Native) (owners : state.beacons = []) (keys : state.pool.keys = []) :
    Aligned setup state := by
  simp [Aligned, RegistrationNativeKemRosterAlignment.Holds, RegistrationNativePlatformOwnerInvariants.Holds,
    RegistrationNativeKemBirthInvariant.Holds, RegistrationNativeKemBirthInvariant.Owns,
    RegistrationNativeKemBirthPool.Generated, RegistrationNativePrekeyCoherence.Holds, owners, keys]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.logged_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.logged_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.logged_program_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.logged_program_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.InitialAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.InitialAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.initial_query_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.initial_query_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.read_query_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.read_query_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.clock_query_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.clock_query_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.clock_program_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.clock_program_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.empty_native_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.empty_native_handles
