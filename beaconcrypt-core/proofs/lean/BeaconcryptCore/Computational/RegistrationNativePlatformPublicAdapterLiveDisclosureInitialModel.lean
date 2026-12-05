-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
/-! The initial-payload experiment retains the complete actual source tape together with its internally maintained Carrier and frozen pre-Build Carrier. Its ordinary replies still use the named private-application projection. This production-command model is the base for the combined read/initial experiment; ordinary test/fresh services are added separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec Spec Admissible project)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private dispatch record recordOrdinary)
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

abbrev State := Base (n:=n) configuration created credential ×Private R×Option (Base (n:=n) configuration created credential)

noncomputable def basePhysical (before : Base (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P :=
  RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before

noncomputable def physical (before :State (n:=n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R ((P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) × Private R) :=
  let stored:=basePhysical configuration created credential before.1
  {stored with backend:=(stored.backend.1,stored.backend.2,before.2.1)}

noncomputable def sourceObjects (before :Base (n:=n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.objects (basePhysical configuration created credential before)

noncomputable def baseHandler := RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) configuration created credential

private theorem base_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Base (n := n) configuration created credential) :
    (fun result => embed (result.1, basePhysical configuration created credential result.2)) <$>
      (baseHandler configuration created credential query).run before =
      run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created query)
        (basePhysical configuration created credential before) := by
  have law := RegistrationNativePlatformPublicAdapterLoggedJoint.program_source configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simpa only [simulateQ_spec_query, basePhysical, baseHandler] using law

noncomputable def ordinary (query :OrdinarySpec.Domain) :StateT (State (n:=n) configuration created credential) ProbComp (OrdinarySpec.Range query) :=
  fun before=>(fun result=>(project query result.1,
    result.2,recordOrdinary query result.1 (sourceObjects configuration created credential result.2) before.2.1,before.2.2)) <$>
    (baseHandler configuration created credential (.inl query)).run before.1

noncomputable def challenge (bit :Bool) (session :Nat) (left right :Slice U8) :
    StateT (State (n:=n) configuration created credential) ProbComp (Option PqxdhServerRegistrationPublication.Response) :=
  fun before=>
    if !before.2.1.selected.isSome ∧Admissible left right then
      let frozen:=dispatch session left right bit (sourceObjects configuration created credential before.1) before.2.1
      (fun result=>(result.1,result.2,
        record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right result.1)
          (sourceObjects configuration created credential result.2) frozen,some before.1)) <$>
        (baseHandler configuration created credential (.inl (.inr (.build session (some (if bit then right else left)))))).run before.1
    else pure (none,before.1,
      record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none)
        (sourceObjects configuration created credential before.1) before.2.1,before.2.2)

noncomputable def handler (bit :Bool) :QueryImpl Spec (StateT (State (n:=n) configuration created credential) ProbComp)
  | .inl query=>ordinary configuration created credential query
  | .inr (.build session left right)=>challenge configuration created credential bit session left right

/-- Ordinary commands retain the exact actual SDK return, carrier and projected private-application observation. -/
theorem ordinary_source (query :OrdinarySpec.Domain) (before :State (n:=n) configuration created credential) :
    (fun result=>embed (result.1,physical configuration created credential result.2)) <$>
      (ordinary configuration created credential query).run before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) query)
        (physical configuration created credential before) :=by
  simp only [ordinary,StateT.run,Functor.map_map]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe]
  have erased:RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (physical configuration created credential before)=
      basePhysical configuration created credential before.1:=rfl
  rw [erased,←base_query configuration created credential (.inl query) before.1,
    Functor.map_map]
  rfl

/-- The adaptive challenge freezes the maintained pre-Build carrier and then executes the original actual SDK Build. -/
theorem challenge_source (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :State (n:=n) configuration created credential) :
    (fun result=>embed (result.1,physical configuration created credential result.2)) <$>
      (challenge configuration created credential bit session left right).run before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit session left right)
        (physical configuration created credential before) :=by
  by_cases admitted:!before.2.1.selected.isSome ∧Admissible left right
  · simp only [challenge,StateT.run,ite_eq_left admitted,Functor.map_map]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.inspect_run,pure_bind]
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.join_objects]
    have trace:(physical configuration created credential before).backend.2.2=before.2.1:=rfl
    rw [trace,ite_eq_left admitted]
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.selectedBuild_run,bind_map_left]
    have erased:RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (physical configuration created credential before)=
      basePhysical configuration created credential before.1:=rfl
    rw [erased,←base_query configuration created credential
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1]
    rw [bind_map_left,map_eq_bind_pure_comp]
    apply bind_congr
    rintro ⟨reply,next⟩
    dsimp only [embed]
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate,pure_bind]
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure]
    rfl
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused]
    · simp only [challenge,StateT.run,ite_eq_right admitted,map_pure]
      rfl
    · exact admitted

/-- Every query, including public refusal and selected Build, has the literal original source poststate and private-application reply. -/
theorem query (bit :Bool) (selected :Spec.Domain) (before :State (n:=n) configuration created credential) :
    (fun result=>embed (result.1,physical configuration created credential result.2)) <$>
      (handler configuration created credential bit selected).run before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit selected)
        (physical configuration created credential before) :=by
  cases selected with
  | inl selected=>exact ordinary_source configuration created credential selected before
  | inr selected=>cases selected with
    | build session left right=>exact challenge_source configuration created credential bit session left right before

/-- The maintained native/source carrier and frozen challenge snapshot are transported internally through the entire adaptive continuation. -/
theorem program (bit :Bool) (work :OracleComp Spec A) (before :State (n:=n) configuration created credential) :
    (fun result=>embed (result.1,physical configuration created credential result.2)) <$>
      (simulateQ (handler configuration created credential bit) work).run before=
      run (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit) work)
        (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program
    (handler configuration created credential bit)
    (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit)
    (physical configuration created credential) (query configuration created credential bit) work before

/-- Each supported adaptive initial-payload run retains its same actual source callback path, including the selected real Build; public guard refusals create no callback. -/
theorem original_path (bit : Bool) (work : OracleComp Spec A) (before : State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support ((simulateQ (handler configuration created credential bit) work).run before)) :
    ∃ calls, RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) before.1 calls result.2.1 := by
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
      simp only [handler, ordinary, StateT.run, support_map] at called
      obtain ⟨⟨reply, actualAfter⟩, actual, same⟩ := called
      cases same
      obtain ⟨calls, path⟩ := ih _ _ result continued
      exact ⟨⟨.inl selected, before.1, reply, actualAfter⟩ :: calls,
        .cons (⟨.inl selected, before.1, reply, actualAfter⟩ : RegistrationNativeStageTrace.Call
          RegistrationNativePlatformPublicAdapterLowSpec.Spec (Base (n := n) configuration created credential)) actual _ _ path⟩
    | inr selected => cases selected with
      | build session left right =>
        by_cases admitted : !before.2.1.selected.isSome ∧ Admissible left right
        · simp only [handler, challenge, StateT.run, ite_eq_left admitted, support_map] at called
          obtain ⟨⟨reply, actualAfter⟩, actual, same⟩ := called
          cases same
          obtain ⟨calls, path⟩ := ih _ _ result continued
          exact ⟨⟨.inl (.inr (.build session (some (if bit then right else left)))), before.1, reply, actualAfter⟩ :: calls,
            .cons (⟨.inl (.inr (.build session (some (if bit then right else left)))), before.1, reply, actualAfter⟩ :
              RegistrationNativeStageTrace.Call RegistrationNativePlatformPublicAdapterLowSpec.Spec
                (Base (n := n) configuration created credential)) actual _ _ path⟩
        · simp only [handler, challenge, StateT.run, ite_eq_right admitted, mem_support_pure_iff] at called
          cases called
          exact ih none (before.1,
            record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none)
              (sourceObjects configuration created credential before.1) before.2.1, before.2.2) result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.original_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.original_path
