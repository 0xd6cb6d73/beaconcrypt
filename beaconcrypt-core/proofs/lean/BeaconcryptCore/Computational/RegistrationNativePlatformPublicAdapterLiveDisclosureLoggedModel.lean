-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
/-! The actual source-operation tape and maintained SDK carrier remain jointly associated through arbitrary adaptive live reads. Every original callback records its actual source stages in this same run; reads retain that tape and expose only the selected current field. No source-log marginal is substituted for this joint execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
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

abbrev Base := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

abbrev State := Base (n := n) configuration created credential × History source KemSK

noncomputable def basePhysical (before : Base (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P :=
  RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before

noncomputable def physical (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R ((P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) × History source KemSK) :=
  let stored := basePhysical (n := n) configuration created credential before.1
  { stored with backend := (stored.backend.1, (stored.backend.2, before.2)) }

abbrev Spec := RegistrationNativePlatformPublicAdapterLowSpec.Spec +
  RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

noncomputable def handler : QueryImpl (Spec (source := source) (KemSK := KemSK))
    (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, tick before.2))) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1
  | .inr request => fun before =>
      let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1
      pure (reply, (before.1, note request reply before.2))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The native selected read is the literal field of the actual currently returned source objects. -/
theorem read_reply (request : Request) (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views request
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (physical (n := n) configuration created credential before)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1 := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source
    configuration.view configuration.views setup.joint created credential before.1.1.1.1 before.1.1.2.base request

/-- Each original callback or selected read has its literal source reply and complete physical poststate. -/
theorem query (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical (n := n) configuration created credential result.2)) <$>
      (handler (n := n) configuration created credential selected).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) selected)
        (physical (n := n) configuration created credential before) := by
  cases selected with
  | inl selected =>
    simp only [handler, StateT.run, Functor.map_map]
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.ordinary,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift]
    have original := RegistrationNativePlatformPublicAdapterLoggedJoint.program_source
      configuration created credential (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query selected) before.1
    simp only [simulateQ_spec_query] at original
    have associated := congrArg (fun computation =>
      (fun result => (result.1, result.2.1, result.2.2, tick before.2)) <$> computation) original
    simp only [Functor.map_map] at associated
    exact associated
  | inr selected =>
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step]
    simp only [handler, StateT.run, map_pure]
    rw [read_reply configuration created credential]
    rfl

/-- The maintained source carrier supplies the correspondence internally for every adaptive disclosure client. -/
theorem program (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical (n := n) configuration created credential result.2)) <$>
      (simulateQ (handler (n := n) configuration created credential) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created)) work)
        (physical (n := n) configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program
    (handler (n := n) configuration created credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created))
    (physical (n := n) configuration created credential) (query configuration created credential) work before

/-- Every supported adaptive disclosure run retains an actual original-callback path with exactly the same before/after carrier and source-stage tape. Read-dependent choices remain the choices of this run. -/
theorem original_path (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support ((simulateQ (handler (n := n) configuration created credential) work).run before)) :
    ∃ calls, RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential)
      before.1 calls result.2.1 := by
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
      obtain ⟨calls, path⟩ := ih original.1 (original.2, tick before.2) result continued
      exact ⟨⟨selected, before.1, original.1, original.2⟩ :: calls,
        .cons (⟨selected, before.1, original.1, original.2⟩ : RegistrationNativeStageTrace.Call
          RegistrationNativePlatformPublicAdapterLowSpec.Spec (Base (n := n) configuration created credential))
          actual _ _ path⟩
    | inr selected =>
      simp only [handler, StateT.run, mem_support_pure_iff] at called
      cases called
      exact ih (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read
        created credential selected before.1.1.1.1.1)
        (before.1, note selected (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read
          created credential selected before.1.1.1.1.1) before.2) result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.read_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.read_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.original_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.original_path
