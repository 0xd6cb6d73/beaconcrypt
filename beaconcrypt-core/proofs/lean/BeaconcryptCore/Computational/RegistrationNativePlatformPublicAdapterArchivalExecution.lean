-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost

/-! The archival run is the same initialized current source execution, with a typed classical-secret projection of its actual private observations. Erasure recovers the canonical profile for every original observer. This operational result does not identify the archive with the legacy later-disclosure game and asserts no confidentiality theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]

open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose completeAnnotate)
variable {Value : Type}

/-- Only the first client's result is passed to the post client; source objects and the private secrecy ledger are not returned. -/
def firstReply (output : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
    (Value × RegistrationNativeLedger.State)) : RustM Value :=
  (fun value => value.1.1) <$> output.1

/-- The second client receives only its first result and the advertised archive. Its services retain the actual terminal caches and platform. -/
noncomputable def continueWith {Out : Type}
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (output : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Value × RegistrationNativeLedger.State))
    (second : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    ProbComp (Out × (RegistrationNativePlatformSdkReification.Backend n KemSK × P)) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
    configuration.agreement.representation created RegistrationNativePlatformMldsaProgram.coins)
    (second (firstReply output)
      (disclose (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view initial output)))).run
      (output.2.1, output.2.2.1)

/-- One actual source run is sampled once; the archive and terminal result refer to that same run. -/
noncomputable def profile (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (decision : RegistrationNativeExperiment.Public →
      RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Value × RegistrationNativeLedger.State) × Archive → Bool) :
    StateT P ProbComp Bool := fun previous => do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure (false, previous)
  | some ready =>
    let initial := RegistrationNativePlatformPublicAdapterExecution.initial packet.val.2 ready previous
    (fun output => (decision ready.initial.public
      (completeAnnotate configuration.view (RegistrationNativePlatformPublicAdapterSourceRuntime.objects initial) output),
      output.2.2.1)) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created)
          (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode adversary ready.initial.public)) initial

/-- Forgetting the archive preserves the complete canonical run and every original observation, including the original handling of terminal source failure. -/
theorem profile_erase (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (decision : RegistrationNativeExperiment.Public → (Value × RegistrationNativeLedger.State) →
      RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P → Bool) :
    profile (n := n) configuration identityIndex identifier rng bounds mode adversary
      (fun publication annotated => (RegistrationNativePlatformPublicAdapterExecution.observe decision publication annotated.1).1) =
      RegistrationNativePlatformPublicAdapterExecution.profile (n := n) configuration identityIndex identifier rng bounds mode adversary decision := by
  funext previous
  unfold profile RegistrationNativePlatformPublicAdapterExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready => rfl

/-- The current source run, advertised classical capture, and adaptive public-service post phase share one terminal backend. No protocol method is available during the post phase. -/
noncomputable def game {Out : Type} (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (decision : RegistrationNativeExperiment.Public →
      RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Value × RegistrationNativeLedger.State) →
      Out → RegistrationNativePlatformSdkReification.Backend n KemSK → Bool) : StateT P ProbComp Bool := fun previous => do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure (false, previous)
  | some ready =>
    let initial := RegistrationNativePlatformPublicAdapterExecution.initial packet.val.2 ready previous
    let output ← RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created)
        (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode first ready.initial.public)) initial
    let post ← continueWith configuration ready.initial.created
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects initial) output (second ready.initial.public)
    pure (decision ready.initial.public output post.1 post.2.1, post.2.2)

/-- A pure post client and erasure of the capture recover the exact current canonical profile. This is not a deletion of queries from a disclosure-dependent client. -/
theorem game_no_post (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (decision : RegistrationNativeExperiment.Public → (Value × RegistrationNativeLedger.State) →
      RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P → Bool) :
    game (n := n) configuration identityIndex identifier rng bounds mode first
      (fun _ _ _ => pure ())
      (fun publication output _ _ => (RegistrationNativePlatformPublicAdapterExecution.observe decision publication output).1) =
      RegistrationNativePlatformPublicAdapterExecution.profile (n := n) configuration identityIndex identifier rng bounds mode first decision := by
  funext previous
  unfold game RegistrationNativePlatformPublicAdapterExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready =>
    simp only [continueWith, simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution.profile_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution.profile_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution.game_no_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution.game_no_post
