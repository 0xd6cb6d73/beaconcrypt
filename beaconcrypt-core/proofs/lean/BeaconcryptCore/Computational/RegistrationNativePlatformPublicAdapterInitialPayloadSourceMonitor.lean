-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLowClient
/-! The actual initialized carrier execution projects to the public monitor compiler. Token presence is derived from the supported literal SDK callback, and challenge eligibility is frozen from that same public prefix before payload-dependent work. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec SourceSpec Spec Admissible project)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (Base State sourceObjects baseHandler ordinary challenge handler)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
private theorem map_support {X Y : Type} (work : ProbComp X) (left right : X → Y)
    (same : ∀ value ∈ support work, left value = right value) : left <$> work = right <$> work := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact OracleComp.bind_congr_of_forall_mem_support work fun value member => congrArg pure (same value member)

private theorem map_apply {S X Y : Type} (project : X → Y) (work : StateT S ProbComp X) (before : S) :
    (project <$> work) before = Prod.map project id <$> work before := StateT.run_map project work before

variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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


noncomputable def monitor (before : State (n := n) configuration created credential) : Monitor :=
  {available := fun handle => ((sourceObjects configuration created credential before.1).tokens handle).isSome
   selected := before.2.1.selected.map (fun receipt =>
     RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.publicTarget receipt.target)
   transcript := before.2.1.transcript
   application := before.2.1.application}

/-- Every literal ordinary source callback updates precisely the public monitor and the private application observation. -/
theorem ordinary_project (query : OrdinarySpec.Domain) (before : State (n := n) configuration created credential) :
    (fun result => ((result.1, monitor configuration created credential result.2), result.2.1)) <$>
      (ordinary configuration created credential query).run before =
    (simulateQ (baseHandler configuration created credential)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary query).run
        (monitor configuration created credential before))).run before.1 := by
  simp only [ordinary, StateT.run, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.ordinary,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
    simulateQ_map, simulateQ_spec_query, map_apply]
  apply map_support
  intro result supported
  have present := RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.public_step
    configuration created credential query before.1 result supported
  dsimp only [Function.comp_apply, Prod.map, monitor,
    RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.recordOrdinary,
    RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.recorded,
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary]
  rw [present]
  rfl

/-- The challenge monitor freezes the actual public pre-Build target and preserves it through every later source result. -/
theorem challenge_project (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State (n := n) configuration created credential) :
    (fun result => ((result.1, monitor configuration created credential result.2), result.2.1)) <$>
      (challenge configuration created credential bit session left right).run before =
    (simulateQ (baseHandler configuration created credential)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge bit session left right).run
        (monitor configuration created credential before))).run before.1 := by
  by_cases admitted : !before.2.1.selected.isSome ∧ Admissible left right
  · have allowed : !(monitor configuration created credential before).selected.isSome ∧ Admissible left right := by
      simpa only [monitor, Option.isSome_map] using admitted
    simp only [challenge, RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge, StateT.run,
      ite_eq_left admitted, ite_eq_left allowed, bind_pure_comp, simulateQ_map,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query, map_apply, Functor.map_map]
    apply map_support
    intro result supported
    have present := RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.public_step
      configuration created credential (.inr (.build session (some (if bit then right else left)))) before.1 result supported
    dsimp only [Function.comp_apply, Prod.map, monitor,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.publicTarget,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch.target, Option.map_some]
    rw [present]
    rfl
  · have rejected : ¬(!(monitor configuration created credential before).selected.isSome ∧ Admissible left right) := by
      simpa only [monitor, Option.isSome_map] using admitted
    simp only [challenge, RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.challenge, StateT.run,
      ite_eq_right admitted, ite_eq_right rejected, simulateQ_pure, map_pure]
    rfl

/-- Each adaptive challenge/ordinary query is implemented by the public compiler on the same actual source callback. -/
theorem query_project (bit : Bool) (query : Spec.Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => ((result.1, monitor configuration created credential result.2), result.2.1)) <$>
      (handler configuration created credential bit query).run before =
    (simulateQ (baseHandler configuration created credential)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.handler bit query).run
        (monitor configuration created credential before))).run before.1 := by
  cases query with
  | inl query => exact ordinary_project configuration created credential query before
  | inr query => cases query with
    | build session left right => exact challenge_project configuration created credential bit session left right before

/-- The complete actual adaptive source execution is the constructed ordinary-source compiler, with the same public target and exact private application results. -/
theorem program_project (bit : Bool) (work : OracleComp Spec A)
    (before : State (n := n) configuration created credential) :
    (fun result => ((result.1, monitor configuration created credential result.2), result.2.1)) <$>
      (simulateQ (handler configuration created credential bit) work).run before =
    (simulateQ (baseHandler configuration created credential)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile bit work
        (monitor configuration created credential before))).run before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure,
      RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile]
  | query_bind query next ih =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLowClient.compile,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [←query_project configuration created credential bit query before, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    exact ih reply after

open Classical
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Eligibility of the same actual frozen receipt is a predicate only of the compiled public target. -/
theorem eligible_project {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto codec before.2.1 =
      (monitor configuration created credential before).selected.any
        (fun target => decide (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.PublicJ crypto codec target)) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible, monitor,
    Option.any_map, RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual empty session table initializes the public monitor with no available token, without an adversary-supplied selector. -/
theorem initial_monitor (before : Base (n := n) configuration created credential)
    (empty : before.1.1.1.server.sessions = []) :
    monitor configuration created credential (before, {}, none) = ({} : Monitor) := by
  have absent : (fun handle => ((sourceObjects configuration created credential before).tokens handle).isSome) =
      (fun _ => false) := by
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.source_presence]
    change RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available before.1.1.1.server.sessions = _
    rw [empty]
    rfl
  dsimp only [monitor]
  rw [absent]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.ordinary_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.ordinary_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.challenge_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.challenge_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.query_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.query_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.program_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.program_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.eligible_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.eligible_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.initial_monitor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceMonitor.initial_monitor
