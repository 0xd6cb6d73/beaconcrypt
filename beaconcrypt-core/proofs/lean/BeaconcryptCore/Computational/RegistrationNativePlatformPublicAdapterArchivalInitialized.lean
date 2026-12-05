-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution
/-! The actual initialized archival source run starts from the existing constructor/pin receipt and internally derived carrier. Constructor refusal and pin failure remain the same absent initialization; no caller startup equation is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem map_ok {X Y : Type} (function : X → Y) (value : X) :
    function <$> (RustM.ok value) = RustM.ok (function value) := rfl

variable {n :Nat} {I KemSK P E R Error S A :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
local notation "Packet" => {value // value ∈ support
  (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng)}

noncomputable def publicState (packet : Packet)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration ready.initial.created ready.initial.credential) :=
  ⟨((ready.initial.state, previous), RegistrationNativePlatformPublicAdapterTypedAudit.empty),
    RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator configuration.view configuration.views objects ensureInit
      serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The source initialization used in the archival game is exactly the same constructor/pin receipt's physically normalized source Store. -/
theorem initial (packet : Packet)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration ready.initial.created ready.initial.credential
      (publicState configuration objects ensureInit serverEd previous identityIndex identifier rng packet ready returned) [] =
    RegistrationNativePlatformPublicAdapterExecution.initial packet.val.2 ready previous := by
  have same := RegistrationNativePlatformPublicAdapterInitializationPhysical.physical setup configuration.generator configuration.view configuration.views objects ensureInit
    serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned
  exact congrArg (fun stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P =>
    {stored with backend := (stored.backend.1, (stored.backend.2,
      ([] : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)))}) same

variable {Value Out : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) →
  RegistrationNativePlatformSdkReification.Backend n KemSK → Out → RegistrationNativePlatformSdkReification.Backend n KemSK → Bool)


noncomputable def afterInitial (initial : RegistrationNativeExperiment.Initial n KemSK source) : StateT P ProbComp Bool := fun previous => do
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration initial.created initial.credential)
    (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode first initial.public)).run
      ((initial.state, previous), [])
  let reached := RegistrationNativePlatformPublicAdapterArchivalCore.backend result.2
  let post ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
    configuration.agreement.representation initial.created RegistrationNativePlatformMldsaProgram.coins)
      (second initial.public (.ok result.1.1)
        (RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
          (RegistrationNativePlatformPublicAdapterArchivalCore.complete initial.created initial.state result)))).run reached
  pure (decision initial.public (.ok result.1) reached.1 post.1 post.2.1, post.2.2)

noncomputable def sourceAfter (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) : ProbComp (Bool × P) := do
  let initial := RegistrationNativePlatformPublicAdapterExecution.initial packet.val.2 ready previous
  let output ← RegistrationNativePlatformPublicAdapterSourceRuntime.run
    (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created)
      (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode first ready.initial.public)) initial
  let post ← RegistrationNativePlatformPublicAdapterArchivalExecution.continueWith configuration ready.initial.created
    (RegistrationNativePlatformPublicAdapterSourceRuntime.objects initial) output (second ready.initial.public)
  pure (decision ready.initial.public (Prod.fst <$> output.1) output.2.1 post.1 post.2.1, post.2.2)

include objects serverEd in
/-- The initialized source run and post handoff use the same actual constructor receipt, internally represented native execution and terminal caches. -/
theorem after_ready (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    sourceAfter configuration previous identityIndex identifier rng bounds mode first second decision packet ready =
      (afterInitial configuration bounds mode first second decision ready.initial).run previous := by
  let before := publicState configuration objects ensureInit serverEd previous identityIndex identifier rng packet ready returned
  have initialEq := initial configuration objects ensureInit serverEd previous identityIndex identifier rng packet ready returned
  have objectsEq : RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration ready.initial.created ready.initial.credential before.1 before.2) =
      RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterExecution.initial packet.val.2 ready previous) := by
    exact congrArg (fun current : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P =>
      RegistrationNativePlatformPublicAdapterSourceRuntime.objects current) initialEq
  have viewEq := RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view configuration ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode first ready.initial.public) before []
  rw [initialEq, objectsEq] at viewEq
  let continuation (view : (RustM (Value × RegistrationNativeLedger.State) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK × P)) ×
      RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal) : ProbComp (Bool × P) := do
    let post ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
      configuration.agreement.representation ready.initial.created RegistrationNativePlatformMldsaProgram.coins)
      (second ready.initial.public (Prod.fst <$> view.1.1) view.2)).run view.1.2
    pure (decision ready.initial.public view.1.1 view.1.2.1 post.1 post.2.1, post.2.2)
  have same := congrArg (fun computation => computation >>= continuation) viewEq
  simp only [bind_map_left] at same
  simpa only [sourceAfter, afterInitial, continuation,
    RegistrationNativePlatformPublicAdapterArchivalExecution.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalExecution.firstReply,
    Functor.map_map, Function.comp_def, map_ok, StateT.run, before, publicState,
    RegistrationNativePlatformPublicAdapterArchivalCapture.capture, List.flatMap_nil] using same

noncomputable def game : StateT P ProbComp Bool := fun previous => do
  let initialized ← RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier
  match initialized with
  | none => pure (false, previous)
  | some initial => (afterInitial configuration bounds mode first second decision initial).run previous

include objects serverEd in
/-- The canonical initialized current-source archival game and the exact current native two-phase game agree. The same constructor/pin absence is retained, and the post adversary receives only its first reply and normalized classical reveal. -/
theorem game_source :
    game (n := n) configuration ensureInit identityIndex identifier bounds mode first second decision =
    RegistrationNativePlatformPublicAdapterArchivalExecution.game (n := n) configuration identityIndex identifier rng bounds mode first second
      (fun publication output result after => decision publication (Prod.fst <$> output.1) output.2.1 result after) := by
  funext current
  unfold game RegistrationNativePlatformPublicAdapterArchivalExecution.game
  have startup := RegistrationNativePlatformPublicAdapterInitializationPhysical.native (n := n) setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter current identityIndex identifier rng
  rw [← startup, bind_map_left]
  apply bind_congr
  intro packet
  cases selected : packet.val.1.ready with
  | none => simp only [AdapterServerConstructorRunner.nativeView, selected, Option.map_none]
  | some ready =>
    simpa only [AdapterServerConstructorRunner.nativeView, selected, Option.map_some, sourceAfter] using
      (after_ready configuration objects ensureInit serverEd current identityIndex identifier rng bounds mode first second decision packet ready selected).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized.after_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized.after_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized.game_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialized.game_source
