-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileQuietStep
/-! Explicit one-query run laws expose the original joined source callback and its exact initial/private public-receipt updates. These laws unfold only the high wrappers, retaining the actual lower source implementation and every absent reply. -/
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

/-- The actual ordinary initial query is one literal root-joint callback with the original private/public observations. -/
theorem source_ordinary_run (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Knowledge) (flag : Bool) :
    (sourceHandler configuration created credential correct policy serverKid bounds bit (.inl (.inl query))).run (before, flag) =
    (fun result => (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
      ordinaryAfter configuration created credential query result.1 before result.2
        (before.2 ++ [⟨before.1.1.2.2.position, result.2.2.2.position,
          ⟨.inl (.inl (.inl query)), RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1⟩⟩]), flag)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct (.inl query)).run before.1.1 := by
  simp only [sourceHandler, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock,
    ordinaryAfter, StateT.run, Functor.map_map]

/-- The admitted initial source query freezes before exactly the selected literal Build callback. -/
theorem source_challenge_run (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : Knowledge) (flag : Bool)
    (admitted : !before.1.2.1.initial.selected.isSome ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    (sourceHandler configuration created credential correct policy serverKid bounds bit
      (.inl (.inr (.build session left right)))).run (before, flag) =
    (fun result => (result.1,
      challengeAfter configuration created credential bit session left right result.1 before result.2
        (before.2 ++ [⟨before.1.1.2.2.position, result.2.2.2.position,
          ⟨.inl (.inl (.inr (.build session left right))), result.1⟩⟩]), flag)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.build session (some (if bit then right else left)))))).run before.1.1 := by
  simp only [sourceHandler, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock,
    challengeAfter, StateT.run, ite_eq_left admitted, Functor.map_map]

/-- A refused initial attempt records its exact public receipt while making no source callback. -/
theorem source_refused_run (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : Knowledge) (flag : Bool)
    (refused : ¬ (!before.1.2.1.initial.selected.isSome ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)) :
    (sourceHandler configuration created credential correct policy serverKid bounds bit
      (.inl (.inr (.build session left right)))).run (before, flag) =
    pure (none, refusedAfter configuration created credential session left right before
      (before.2 ++ [⟨before.1.1.2.2.position, before.1.1.2.2.position,
        ⟨.inl (.inl (.inr (.build session left right))), none⟩⟩]), flag) := by
  simp only [sourceHandler, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock,
    refusedAfter, StateT.run, ite_eq_right refused, map_pure]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Direct source reads use the actual current native pool and fields, before any private receipt normalization. -/
noncomputable def readReply (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Knowledge) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1.1.1

/-- The original direct-read source reply is recorded once, or the explicit policy branch raises its sticky flag. -/
theorem source_read_run (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Knowledge) (flag : Bool) :
    (sourceHandler configuration created credential correct policy serverKid bounds bit (.inr request)).run (before, flag) =
    if policy before.1.2.1.initial.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1) request then
      pure (none, before, true)
    else pure (readReply configuration created credential request before,
      readAfter configuration created credential request (readReply configuration created credential request before) before
        (before.2 ++ [⟨before.1.1.2.2.position, before.1.1.2.2.position,
          ⟨.inr request, readReply configuration created credential request before⟩⟩]), flag) := by
  simp only [sourceHandler, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock,
    readAfter, readReply, StateT.run, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_ordinary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_ordinary_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_challenge_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_challenge_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_refused_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_refused_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.readReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.readReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_read_run
