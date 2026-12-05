-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileCapture
/-! The exact source post-callback constructors have the executable initial client view. Observed root updates and literal opening counts are derived from the actual callback, while initial public transcript and private application updates remain separate from the unused record ledger. -/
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

/-- The full original ordinary source metadata update, followed by the outer private public-fact tape. -/
noncomputable def ordinaryAfter (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (before : Knowledge) (after : Joint) (receipts : Receipts) : Knowledge :=
  ((after, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.recordOrdinary query reply
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects configuration created credential after)
    before.1.2.1, before.1.2.2), receipts)

/-- The exact pre-Build source mark and post-reply receipt preserve the original frozen source carrier. -/
noncomputable def challengeAfter (bit : Bool) (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (before : Knowledge) (after : Joint) (receipts : Receipts) : Knowledge :=
  ((after, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.recordChallenge bit session left right reply
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects configuration created credential after)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.markChallenge
      (fun previous => previous.2) bit session left right
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.basePhysical configuration created credential before.1.1).backend.2,
        before.1.2.1)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects configuration created credential before.1.1)),
    some before.1.1.1), receipts)

/-- The actual ordinary callback has precisely the client's one root/history/count update and original reply projection. -/
theorem ordinary_view_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Knowledge) (after : Joint) (receipts : Receipts) (flag : Bool)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (called : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct (.inl query)).run before.1.1)) :
    view configuration created credential (ordinaryAfter configuration created credential query reply before after receipts, flag) =
    afterOrdinary query reply
      { view configuration created credential (before, flag) with
        lower := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow none (.inl query) reply
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.1.1.2.2 after.2.2)
          (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1)
          (view configuration created credential (before, flag)).lower
        sourceOrdinal := (view configuration created credential (before, flag)).sourceOrdinal + 1 } := by
  dsimp only [ordinaryAfter, view]
  rw [RegistrationNativePlatformPublicAdapterLiveFsServerView.roots_step configuration created credential correct
    (.inl query) before.1.1 after reply called,
    source_position_step configuration created credential correct (.inl query) before.1.1 after reply called]
  rfl

/-- The complete actual selected Build retains the exact opening receipt and both-alternative public entry on every reply. -/
theorem challenge_view_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : Knowledge) (after : Joint) (receipts : Receipts) (flag : Bool)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (called : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct (.inl (.inr (.build session (some (if bit then right else left)))))).run before.1.1)) :
    view configuration created credential
      (challengeAfter configuration created credential bit session left right reply before after receipts, flag) =
    afterChallenge session left right reply
      (afterSelected bit session left right
        (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1)
        (view configuration created credential (before, flag)) reply
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs before.1.1.2.2 after.2.2)) := by
  dsimp only [challengeAfter, view]
  rw [RegistrationNativePlatformPublicAdapterLiveFsServerView.roots_step configuration created credential correct
    (.inl (.inr (.build session (some (if bit then right else left))))) before.1.1 after reply called,
    source_position_step configuration created credential correct
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1.1 after reply called]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Ordinary post-callback metadata preserves the actual selected/frozen/clock shape. -/
theorem capture_ordinaryAfter (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (before : Knowledge) (after : Joint) (receipts : Receipts) (held : Capture configuration created credential before) :
    Capture configuration created credential (ordinaryAfter configuration created credential query reply before after receipts) := held

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual selected poststate establishes its frozen carrier and clock even if the Build response is absent. -/
theorem capture_challengeAfter (bit : Bool) (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (before : Knowledge) (after : Joint) (receipts : Receipts) :
    Capture configuration created credential (challengeAfter configuration created credential bit session left right reply before after receipts) :=
  fun _ => ⟨rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ordinaryAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ordinaryAfter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challengeAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challengeAfter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ordinary_view_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ordinary_view_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_view_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.challenge_view_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_ordinaryAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_ordinaryAfter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_challengeAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_challengeAfter
