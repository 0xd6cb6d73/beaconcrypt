-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins
/-! Literal public receipt logging and complete original ordinary source provenance coexist in one same initialized mode O/P experiment. Erasing the extra exact public tape recovers the earlier root-instrumented source profile, and therefore the original initialized modeProfile. Public Finish observations, all historical tested sends, failed callbacks and distinct read/source clocks remain unchanged. This is source instrumentation, not a cryptographic FS or eligibility theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution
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
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript (State)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource (physical initial)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- Erasing only the public receipt tape derives the identical original-model supported execution; the complete root/test state is retained. -/
theorem model_support (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential mode)
    (result : A × State (n := n) configuration created credential mode)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.handler configuration created credential correct serverKid bounds mode)
        work).run before)) :
    (result.1, result.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds mode)
        work).run before.1) := by
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.program_erase
    configuration created credential correct serverKid bounds mode work before, support_map]
  exact ⟨result, supported, rfl⟩

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))

noncomputable def profile (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (decision : (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) → (credential : RegistrationNativeMldsa.Credential source) →
      RegistrationNativeExperiment.Public → (A × State (n := n) configuration created credential mode) → Bool) : StateT P ProbComp Bool :=
  fun previous => do
    let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng
    match returned : packet.val.1.ready with
    | none => pure (false, previous)
    | some ready =>
        (fun result => (decision ready.initial.created ready.initial.credential ready.initial.public result,
          (physical configuration ready.initial.created ready.initial.credential result.2.1).backend.2.1.1)) <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.handler
            configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode)
            (adversary ready.initial.public)).run
              (initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, [])

/-- Exact original record-profile source probability and platform poststate survive public receipt logging, with the same cold draw and no added admission/normality condition. -/
theorem profile_erase (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (decision : (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) → (credential : RegistrationNativeMldsa.Credential source) →
      RegistrationNativeExperiment.Public → (A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential) → Bool) :
    profile configuration correct objects ensureInit serverEd identityIndex identifier rng bounds mode adversary
      (fun current credential publication result => decision current credential publication (result.1, result.2.1)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile configuration correct objects ensureInit serverEd
        identityIndex identifier rng bounds mode adversary decision := by
  funext previous
  unfold profile RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), possible⟩
    have actual := congrArg (Functor.map (fun result => (decision ready.initial.created ready.initial.credential ready.initial.public result,
      (physical configuration ready.initial.created ready.initial.credential result.2).backend.2.1.1)))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.program_erase configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode (adversary ready.initial.public)
        (initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready rfl, []))
    simpa only [packet, Functor.map_map, Prod.map_def, id_eq] using actual

/-- Public receipt logging has exactly the literal original initialized record mode/read source semantics, including its full legitimate Finish outputs and all failure poststates. -/
theorem profile_source (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (decision : RegistrationNativeExperiment.Public →
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Outcome n KemSK R P (A × RegistrationNativeLedger.State) source → Bool) :
    profile configuration correct objects ensureInit serverEd identityIndex identifier rng bounds mode adversary
      (fun _ _ publication result => decision publication (embed ((result.1, result.2.1.1), physical configuration _ _ result.2.1))) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration
        identityIndex identifier rng bounds mode adversary decision :=
  (profile_erase configuration correct objects ensureInit serverEd identityIndex identifier rng bounds mode adversary
    (fun _ _ publication result => decision publication (embed ((result.1, result.2.1), physical configuration _ _ result.2)))).trans
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile_source configuration correct objects ensureInit serverEd
        identityIndex identifier rng bounds mode adversary decision)

/-- The same initialized full public-tape execution derives the actual source origins, all finite directional positions and every historical repeated-test scope internally. -/
theorem initialized (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential mode)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.Invariant configuration ready.initial.created ready.initial.credential result.2.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.initialized configuration correct objects ensureInit serverEd
    identityIndex identifier rng previous packet ready returned bounds mode work (result.1, result.2.1)
      (model_support configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode work
        (initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []) result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.model_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.model_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.profile_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.profile_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.profile_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.profile_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.initialized
