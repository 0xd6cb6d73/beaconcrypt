-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
/-! Actual current-field reads and exact source-prefix receipts share the same full-tape initial-payload Carrier. The hidden initial challenge uses its public admission guard, freezes its actual pre-Build Carrier, and then follows the literal source Build; reads never expose that private snapshot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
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

abbrev Initial := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.State (n := n) configuration created credential
abbrev State := Initial (n := n) configuration created credential × (History source KemSK ×
  List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

noncomputable def physical (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.ReadPlatform
        (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) :=
  let stored := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.physical configuration created credential before.1
  { stored with backend := (stored.backend.1, (stored.backend.2, before.2.1), before.2.2) }

noncomputable def handler (bit : Bool) : QueryImpl (Spec (source := source) (KemSK := KemSK))
    (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl query => fun before => (fun result => (result.1, result.2, tick before.2.1, before.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler configuration created credential bit query).run before.1
  | .inr request => fun before =>
      let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1.1
      let stored := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.physical configuration created credential before.1
      pure (reply, before.1, note request reply before.2.1,
        before.2.2 ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
          (fun current => current.1.2) request reply (stored.backend.2, before.2.1)])

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The reply is selected from the actual current source objects, independently of private challenge snapshots and histories. -/
theorem read_reply (request : Request) (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views request
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (physical configuration created credential before)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1.1 := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source
    configuration.view configuration.views setup.joint created credential before.1.1.1.1.1 before.1.1.1.2.base request

/-- Each combined ordinary/challenge query or live read retains its literal source reply and complete source poststate. -/
theorem query (bit : Bool) (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (handler configuration created credential bit selected).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.readInterpreter configuration created bit selected)
        (physical configuration created credential before) := by
  cases selected with
  | inl selected =>
    simp only [handler, StateT.run, Functor.map_map]
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.readInterpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.interpreter,
      RegistrationNativePlatformPublicAdapterTraceLift.run_lift,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.ordinary,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift]
    have associated := congrArg (fun computation =>
      (fun result => (result.1, result.2.1, (result.2.2, tick before.2.1), before.2.2)) <$> computation)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.query configuration created credential bit selected before.1)
    simp only [Functor.map_map] at associated
    simp only [Functor.map_map]
    convert associated using 1 <;> rfl
  | inr selected =>
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.readInterpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.interpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.operation_run]
    simp only [handler, StateT.run, map_pure]
    rw [read_reply configuration created credential]
    rfl

/-- The combined adaptive source program maintains its Carrier internally and retains the actual read-prefix receipts. -/
theorem program (bit : Bool) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (handler configuration created credential bit) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.readInterpreter configuration created bit) work)
        (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program
    (handler configuration created credential bit)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.readInterpreter configuration created bit)
    (physical configuration created credential) (query configuration created credential bit) work before

/-- Arbitrary read-dependent initial-payload clients retain the path of precisely the actual underlying source callbacks. Rejected challenges contribute no source callback. -/
theorem original_path (bit : Bool) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support ((simulateQ (handler configuration created credential bit) work).run before)) :
    ∃ calls, RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential)
      before.1.1 calls result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨[], .nil _⟩
  | query_bind selected next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    cases selected with
    | inl selected =>
      simp only [handler, StateT.run, support_map] at called
      obtain ⟨original, actual, same⟩ := called
      cases same
      have calledQuery : original ∈ support ((simulateQ
          (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler configuration created credential bit)
          (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.query selected)).run before.1) := by
        simpa only [simulateQ_spec_query, StateT.run] using actual
      obtain ⟨leading, first⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.original_path
        configuration created credential bit _ before.1 original calledQuery
      obtain ⟨trailing, last⟩ := ih original.1 (original.2, tick before.2.1, before.2.2) result continued
      exact ⟨leading ++ trailing, first.append last⟩
    | inr selected =>
      simp only [handler, StateT.run, mem_support_pure_iff] at called
      cases called
      exact ih (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read
        created credential selected before.1.1.1.1.1.1)
        (before.1, note selected (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read
          created credential selected before.1.1.1.1.1.1) before.2.1,
          before.2.2 ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
            (fun current => current.1.2) selected (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read
              created credential selected before.1.1.1.1.1.1)
              ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.physical configuration created credential before.1).backend.2,
                before.2.1)]) result continued

/-- Same-run birth coverage and all directional material positions survive the combined adaptive challenge/read client. -/
theorem recorded (bit : Bool) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (seed : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.Invariant configuration created credential seed before.1.1)
    (supported : result ∈ support ((simulateQ (handler configuration created credential bit) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.Invariant configuration created credential seed result.2.1.1 := by
  obtain ⟨calls, actual⟩ := original_path configuration created credential bit work before result supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.path
    configuration created credential before.1.1 result.2.1.1 calls actual seed prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.read_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.read_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.original_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.original_path

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.recorded
