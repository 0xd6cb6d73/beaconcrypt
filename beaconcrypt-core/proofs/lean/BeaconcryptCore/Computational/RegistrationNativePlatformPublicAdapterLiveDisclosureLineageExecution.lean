-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! Cold startup and the complete adaptive current-field client derive actual root-receipt coverage and source material positions in the same initialized source execution. No starting invariant, root equation or source/runtime equation is a caller premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution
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



variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep (Invariant)

def Valid (output : RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
    (RegistrationNativePlatformSdkReification.Backend n KemSK ×
      ((P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) × History source KemSK))) : Prop :=
  match output.1 with
  | .ok result => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source
      configuration.views (scan output.2.2.1.2 empty) result.2
  | .fail _ | .div => True

noncomputable def invalid (output : RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
    (RegistrationNativePlatformSdkReification.Backend n KemSK ×
      ((P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) × History source KemSK))) : Bool := by
  classical
  exact !decide (Valid configuration output)

noncomputable def start (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) : RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration ready.initial.created ready.initial.credential :=
  let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator
    configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
      configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned
  ((⟨((ready.initial.state, previous), RegistrationNativePlatformPublicAdapterTypedAudit.empty), stored⟩, []), ⟨0, []⟩)

/-- Every supported actual cold-start adaptive disclosure client retains its own actual recorded registration roots and both complete source directions. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration ready.initial.created ready.initial.credential)
        work).run (start (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    Invariant configuration ready.initial.created ready.initial.credential empty result.2.1 := by
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.program configuration ready.initial.created ready.initial.credential
    work (start (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)
      result empty _ supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
      previous identityIndex identifier rng packet ready returned

/-- Every literal current source kernel in that same initialized adaptive run has a reached source birth and its full directional material positions. -/
theorem initialized_lookup (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration ready.initial.created ready.initial.credential)
        work).run (start (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (current : ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration ready.initial.created ready.initial.credential result.2)) = some current) :
    ∃ origin, (scan result.2.1.2 empty).roots owner = some origin ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 current := by
  have maintained := initialized (n := n) configuration objects ensureInit serverEd identityIndex identifier rng
    previous packet ready returned work result supported
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded setup configuration.view configuration.views
    ready.initial.created ready.initial.credential result.2.1.1.1.1 result.2.1.1.2.base (scan result.2.1.2 empty) maintained
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup setup.source configuration.views _ _ actual owner current selected

/-- The actual output of every supported initialized adaptive source run satisfies recorded root coverage and positions. -/
theorem initialized_valid (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration ready.initial.created ready.initial.credential)
        work).run (start (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    Valid configuration (embed (result.1,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration ready.initial.created ready.initial.credential result.2)) := by
  have maintained := initialized (n := n) configuration objects ensureInit serverEd identityIndex identifier rng
    previous packet ready returned work result supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded setup configuration.view configuration.views
    ready.initial.created ready.initial.credential result.2.1.1.1.1 result.2.1.1.2.base (scan result.2.1.2 empty) maintained

include objects serverEd in
/-- The literal initialized public source profile never observes a current kernel without its own actual root receipt and positions. The entire external poststate is retained. -/
theorem profile_valid (adversary : RegistrationNativeExperiment.Public →
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Spec (source := source) (KemSK := KemSK)) A) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.profile (n := n) configuration
      identityIndex identifier rng adversary (fun _ output => invalid configuration output) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.profile (n := n) configuration
      identityIndex identifier rng adversary (fun _ _ => false) := by
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.common_source (n := n)
    configuration objects ensureInit serverEd identityIndex identifier rng adversary (fun _ output => invalid configuration output),
    ← RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.common_source (n := n)
      configuration objects ensureInit serverEd identityIndex identifier rng adversary (fun _ _ => false)]
  funext previous
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.commonProfile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
        setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), possible⟩
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro result supported
    have valid := initialized_valid (n := n) configuration objects ensureInit serverEd identityIndex identifier rng
      previous packet ready rfl (adversary ready.initial.public) result supported
    have flag : invalid configuration (embed (result.1,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical configuration ready.initial.created ready.initial.credential result.2)) = false := by
      simp only [invalid, valid, decide_true, Bool.not_true]
    simp only [Function.comp_def, flag]

include objects serverEd in
/-- The complete original test/fresh ledger and both observation modes retain the same initialized source-root invariant under adaptive live reads. -/
theorem mode_profile_valid (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) A) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration
      identityIndex identifier rng bounds mode adversary (fun _ output => invalid configuration output) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration
      identityIndex identifier rng bounds mode adversary (fun _ _ => false) :=
  profile_valid (n := n) configuration objects ensureInit serverEd identityIndex identifier rng
    (fun publication => RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      publication.serverKeyId bounds mode (adversary publication))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.initialized
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.initialized_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.initialized_lookup
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.initialized_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.initialized_valid
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.profile_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.profile_valid
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.mode_profile_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageExecution.mode_profile_valid
