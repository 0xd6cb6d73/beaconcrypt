-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
/-! The same adaptive current source run carries every actual registration-root receipt and complete source material positions through all command classes and literal current-field reads. Read-dependent continuations retain their actual callback choices and complete chronological tape. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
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


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep (Invariant)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan)
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Live" => RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential

/-- Every actual maintained original callback preserves recorded birth coverage and complete source positions. -/
theorem query (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected) (seed : Shadow)
    (prior : Invariant configuration created credential seed before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before)) :
    Invariant configuration created credential seed after := by
  classical
  by_cases quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet selected
  · exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.query
      configuration created credential selected quiet before after reply seed prior supported).2
  · cases selected with
    | inr refused => exact (quiet trivial).elim
    | inl selected => cases selected with
      | inl coin => exact (quiet trivial).elim
      | inr command => cases command with
        | build handle payload =>
          exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.build
            configuration created credential before after handle payload reply seed supported prior
        | finish index input =>
          exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.finish
            configuration created credential before after index input reply seed supported prior
        | _ => exact (quiet trivial).elim

/-- An actual chronological callback path retains its own root receipts and source material positions. -/
theorem path (before after : Base)
    (calls : List (RegistrationNativeStageTrace.Call RegistrationNativePlatformPublicAdapterLowSpec.Spec Base))
    (actual : RegistrationNativeStageTrace.Path
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) before calls after)
    (seed : Shadow) (prior : Invariant configuration created credential seed before) :
    Invariant configuration created credential seed after := by
  revert prior
  induction actual with
  | nil => exact fun prior => prior
  | cons call called _rest _last _following ih =>
    intro prior
    exact ih (query configuration created credential call.query call.before call.after call.reply seed prior called)

/-- Every arbitrary adaptive current-field disclosure client retains the same actual rooted streams, including all earlier disclosed histories and actual read-dependent callback choices. -/
theorem program (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.Spec
      (source := source) (KemSK := KemSK)) A)
    (before : Live) (result : A × Live) (seed : Shadow)
    (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential) work).run before)) :
    Invariant configuration created credential seed result.2.1 := by
  obtain ⟨calls, actual⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.original_path
    configuration created credential work before result supported
  exact path configuration created credential before.1 result.2.1 calls actual seed prior

/-- A current source kernel after any supported adaptive disclosure run has an actual reached source birth and that birth's complete directional positions. -/
theorem program_lookup (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.Spec
      (source := source) (KemSK := KemSK)) A)
    (before : Live) (result : A × Live) (seed : Shadow)
    (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential) work).run before))
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (current : ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration created credential result.2)) = some current) :
    ∃ origin, (scan result.2.1.2 seed).roots owner = some origin ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 current := by
  have maintained := program configuration created credential work before result seed prior supported
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded
    setup configuration.view configuration.views created credential result.2.1.1.1.1 result.2.1.1.2.base
      (scan result.2.1.2 seed) maintained
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup setup.source configuration.views
    _ (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration created credential result.2))
    actual owner current selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.path
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.program_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.program_lookup
