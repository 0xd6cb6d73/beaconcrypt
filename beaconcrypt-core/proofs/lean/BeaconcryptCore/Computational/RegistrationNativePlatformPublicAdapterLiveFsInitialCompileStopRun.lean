-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileTargetEvent
/-! The exact original sigma-restricted initial event has the same probability after censoring protected reads and keeping the explicit sticky flag. All stop laws and historical disclosure implications are derived from the actual source execution. -/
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


local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Receipts" => List (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.Receipt source KemSK)

local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The original initial source event has exactly the censored client decision probability, with no bad-event loss. -/
theorem stop_event_run {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp Combined Value) (before : Knowledge)
    (initialized : GhostInv configuration created credential target (before, false)) :
    𝒟[(fun result => sourceEvent setup.source canonical budget target winning guess bit
      (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (result.1, physical configuration created credential result.2))) <$>
      (simulateQ (originalHandler configuration created credential correct serverKid bounds bit) work).run before] {true} =
    𝒟[(fun result => clientDecision setup.source canonical budget target winning guess bit result.1
      (view configuration created credential result.2)) <$>
      (simulateQ (sourceHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit) work).run
        (before, false)] {true} := by
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, prEvent_map, prEvent_map]
  have erase := ghost_program_erase configuration created credential correct (stopPolicy created credential target) serverKid bounds bit work (before, false)
  rw [← erase, prEvent_map]
  let event : Value × State → Prop := fun result => sourceEvent setup.source canonical budget target winning guess bit
    (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (result.1, physical configuration created credential result.2.1)) = true
  change Pr{let result ← (simulateQ (ghostHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit) work).run (before, false)}[event result] = _
  have goodGhost : ∀ result ∈ support ((simulateQ (ghostHandler configuration created credential correct
      (stopPolicy created credential target) serverKid bounds bit) work).run (before, false)), event result → ¬result.2.2 = true := by
    rintro ⟨value, current, flag⟩ supported chosen
    have maintained := ghost_seen_program configuration created credential correct target serverKid bounds bit work (before, false)
      initialized (value, current, flag) supported
    have clientChosen := (client_event_view configuration created credential setup.source canonical budget target winning guess bit value current flag maintained.1).trans chosen
    have down := ghost_event_unflagged configuration created credential setup.source budget target winning guess bit value current flag maintained clientChosen
    simp only [down, Bool.false_eq_true, not_false_eq_true]
  calc
    _ = Pr{let result ← (simulateQ (ghostHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit) work).run (before, false)}[event result ∧ ¬result.2.2 = true] :=
      prEvent_congr_of_support _ _ _ (fun result supported => ⟨fun chosen => ⟨chosen, goodGhost result supported chosen⟩, And.left⟩)
    _ = Pr{let result ← (simulateQ (sourceHandler configuration created credential correct (stopPolicy created credential target) serverKid bounds bit) work).run (before, false)}[event result ∧ ¬result.2.2 = true] :=
      stopped_good configuration created credential correct (stopPolicy created credential target) serverKid bounds bit work (before, false) event
    _ = _ := by
      refine prEvent_congr_of_support _ _ _ ?_
      rintro ⟨value, current, flag⟩ supported
      have linked := source_program_linked configuration created credential correct (stopPolicy created credential target)
        serverKid bounds bit work (before, false) initialized.1 (value, current, flag) supported
      dsimp only [event]
      rw [← client_event_view configuration created credential setup.source canonical budget target winning guess bit value current flag linked]
      cases flag <;> simp [clientDecision, view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stop_event_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stop_event_run
