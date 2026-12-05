-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileView
/-! Local capture facts relate the actual source selection to the executable initial client gate. Their shape condition is derived by the original constructor and callbacks before any final compile theorem uses it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential

local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "State" => Knowledge × Bool
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- On actual captured states, the source and client agree whether the single initial challenge was already selected. -/
theorem selected_isSome (before : Knowledge) (held : Capture configuration created credential before) :
    (selectedView configuration created credential before).isSome = before.1.2.1.initial.selected.isSome := by
  cases chosen : before.1.2.1.initial.selected with
  | none =>
    simp only [selectedView, chosen]
    rfl
  | some receipt =>
    have available := held (by simp only [chosen, Option.isSome_some])
    rcases (show (∃ frozen, before.1.2.2 = some frozen) ∧ (∃ clock, before.1.2.1.clock = some clock) from
      ⟨Option.isSome_iff_exists.mp available.1, Option.isSome_iff_exists.mp available.2⟩) with
      ⟨⟨frozen, stored⟩, ⟨clock, timed⟩⟩
    simp [selectedView, chosen, stored, timed]

/-- Every actual lower callback advances the initial client's source ordinal once, including absent and malformed replies. -/
theorem source_position_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (called : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct query).run before)) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan after.1.2).position =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.2).position + 1 := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_length,
    List.length_append, List.length_singleton] using
    congrArg List.length (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.callback_openings
      configuration created credential query before.1 (reply, after.1)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
        configuration created credential correct query before after reply called).1)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_isSome
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_position_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_position_step
