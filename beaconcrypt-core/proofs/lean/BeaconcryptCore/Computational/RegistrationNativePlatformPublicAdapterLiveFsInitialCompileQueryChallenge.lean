-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileQueryOrdinary
/-! The initial two-alternative challenge is transported through the actual observed indexed Build callback. Admission agrees on the maintained source capture, while refused attempts retain their public receipt without an actual low query. -/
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

/-- An admitted source initial challenge has the identical actual observed indexed client execution. -/
theorem challenge_client (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : Knowledge) (flag : Bool)
    (held : Capture configuration created credential before)
    (admitted : !before.1.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    (simulateQ actualSide ((clientChallenge bit session left right).run
      (view configuration created credential (before, flag)))).run
        (sideOf configuration created credential (before, flag)) =
    (fun result => ((result.1, view configuration created credential result.2),
      sideOf configuration created credential result.2)) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit
        (.inl (.inr (.build session left right)))).run (before, flag) := by
  have clientAdmitted : !(view configuration created credential (before, flag)).selected.isSome ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right := by
    simpa only [view, selected_isSome configuration created credential before held] using admitted
  rw [client_challenge_run actualSide bit session left right
    (view configuration created credential (before, flag))
    (sideOf configuration created credential (before, flag)) clientAdmitted]
  simp only [sideOf, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState]
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side configuration created credential
    before.1.1.1.1.1.1 before.1.1.2.1 before.1.1.2.2]
  simp only [pure_bind]
  have low := RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint.joint_low configuration created credential correct
    (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1).parsedAccepts
    (.inl (.inr (.build session (some (if bit then right else left))))) before.1.1
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState,
    RegistrationNativePlatformPublicAdapterLiveFsServerView.opening] at low
  rw [low]
  rw [source_challenge_run configuration created credential correct policy serverKid bounds bit session left right before flag admitted]
  simp only [bind_pure_comp, Functor.map_map]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual called
  exact congrArg (fun current : ClientState n source KemSK =>
    ((actual.1, current),
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential actual.2))
    (challenge_view_step configuration created credential correct bit session left right before actual.2 [] flag actual.1 called).symm

/-- A refused initial challenge emits its unchanged public refusal without invoking a source callback. -/
theorem refused_client (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : Knowledge) (flag : Bool)
    (held : Capture configuration created credential before)
    (refused : ¬(!before.1.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)) :
    (simulateQ actualSide ((clientChallenge bit session left right).run
      (view configuration created credential (before, flag)))).run
        (sideOf configuration created credential (before, flag)) =
    (fun result => ((result.1, view configuration created credential result.2),
      sideOf configuration created credential result.2)) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit
        (.inl (.inr (.build session left right)))).run (before, flag) := by
  have clientRefused : ¬(!(view configuration created credential (before, flag)).selected.isSome ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) := by
    simpa only [view, selected_isSome configuration created credential before held] using refused
  rw [client_refused_run actualSide bit session left right
    (view configuration created credential (before, flag))
    (sideOf configuration created credential (before, flag)) clientRefused,
    source_refused_run configuration created credential correct policy serverKid bounds bit session left right before flag refused]
  rfl

/-- Every initial challenge follows the identical actual callback or its original refusal branch. -/
theorem challenge_client_any (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : Knowledge) (flag : Bool)
    (held : Capture configuration created credential before) :
    (simulateQ actualSide ((clientChallenge bit session left right).run
      (view configuration created credential (before, flag)))).run
        (sideOf configuration created credential (before, flag)) =
    (fun result => ((result.1, view configuration created credential result.2),
      sideOf configuration created credential result.2)) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit
        (.inl (.inr (.build session left right)))).run (before, flag) := by
  by_cases admitted : !before.1.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · exact challenge_client configuration created credential correct policy serverKid bounds bit session left right before flag held admitted
  · exact refused_client configuration created credential correct policy serverKid bounds bit session left right before flag held admitted

/-- Normalizing private KEM receipts preserves the exact actual initial challenge source/client query correspondence. -/
theorem challenge_projected (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8)
    (before : Knowledge) (flag : Bool)
    (held : Capture configuration created credential before) :
    (fun result => ((result.1, view configuration created credential result.2),
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration created credential result.2))) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit (.inl (.inr (.build session left right)))).run (before, flag) =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      ((clientChallenge bit session left right).run (view configuration created credential (before, flag)))).run
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
        (sideOf configuration created credential (before, flag))) := by
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (congrArg (Functor.map (Prod.map id RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide))
      (challenge_client_any configuration created credential correct policy serverKid bounds bit session left right before flag held)).symm.trans
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
        (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
        ((clientChallenge bit session left right).run (view configuration created credential (before, flag)))
        (sideOf configuration created credential (before, flag)))


/-- The initial challenge branch has the exact flattened per-query simulation used by the adaptive initial client. -/
theorem challenge_query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (refused : Option Nat)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : State)
    (held : Capture configuration created credential before.1) :
    Prod.map id (viewSide configuration created credential) <$>
      (sourceHandler configuration created credential correct policy serverKid bounds bit (.inl (.inr (.build session left right)))).run before =
    (((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide
      configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
      (clientHandler created credential policy refused bit)).flattenStateT (.inl (.inr (.build session left right)))).run
        (viewSide configuration created credential before) := by
  simpa only [viewSide, QueryImpl.flattenStateT_mapStateTBase_apply_run, clientHandler,
    Functor.map_map, Prod.map_def, id_eq] using
    congrArg (Functor.map (fun result => (result.1.1, result.1.2, result.2)))
      (challenge_projected configuration created credential correct policy serverKid bounds bit session left right before.1 before.2 held)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refused_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refused_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_client_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_client_any

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_projected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_projected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_query
