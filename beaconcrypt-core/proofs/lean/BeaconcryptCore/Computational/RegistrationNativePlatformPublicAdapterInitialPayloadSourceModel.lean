-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterDispatcher
/-! Every adaptive initial-payload command retains the actual SDK carrier internally. The selected challenge additionally freezes that carrier before Build, while only the original source objects/private trace are projected to execution. This is source correspondence, not a secrecy premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel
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


abbrev Base := RegistrationNativePlatformExtractedSdkPublic.State
  (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n:=n) configuration created credential)

abbrev State := Base (n:=n) configuration created credential ×Private R×Option (Base (n:=n) configuration created credential)

noncomputable def basePhysical (before :Base (n:=n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P :=
  RegistrationNativePlatformPublicAdapterAuditLowModel.physical (n:=n) configuration created credential before.1 before.2

noncomputable def physical (before :State (n:=n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P×Private R) :=
  let stored:=basePhysical configuration created credential before.1
  {stored with backend:=(stored.backend.1,stored.backend.2,before.2.1)}

noncomputable def sourceObjects (before :Base (n:=n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.objects (basePhysical configuration created credential before)

noncomputable def baseHandler :=
  RegistrationNativePlatformExtractedSdkPublic.handler
    (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n:=n) configuration created credential)
    (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n:=n) configuration created credential)
    (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential)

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
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) query)
        (physical configuration created credential before) :=by
  simp only [ordinary,StateT.run,Functor.map_map]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe]
  have erased:RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (physical configuration created credential before)=
      RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential before.1.1 before.1.2:=rfl
  rw [erased,←RegistrationNativePlatformPublicAdapterDispatcher.query configuration created credential (.inl query) before.1,
    Functor.map_map]
  rfl

/-- The adaptive challenge freezes the maintained pre-Build carrier and then executes the original actual SDK Build. -/
theorem challenge_source (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :State (n:=n) configuration created credential) :
    (fun result=>embed (result.1,physical configuration created credential result.2)) <$>
      (challenge configuration created credential bit session left right).run before=
      run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit session left right)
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
      RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential before.1.1 before.1.2:=rfl
    rw [erased,←RegistrationNativePlatformPublicAdapterDispatcher.query configuration created credential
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
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit selected)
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
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit) work)
        (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program
    (handler configuration created credential bit)
    (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit)
    (physical configuration created credential) (query configuration created credential bit) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.ordinary_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.challenge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.challenge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.program
