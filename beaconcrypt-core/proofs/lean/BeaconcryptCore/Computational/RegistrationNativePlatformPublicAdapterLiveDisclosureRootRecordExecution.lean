-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource
/-! The original ordinary record mode/read profile is realized by one actual cold constructor and the root/test-instrumented current source model. Its network interface preserves ordinary Finish plaintext, original mode-P raw receive replies and every repeated same-bit test. Projecting private instrumentation recovers the literal existing initialized modeProfile for every original probabilistic source observer. No initial-payload challenge or extra eligibility gate is inserted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource (physical initial)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))

noncomputable def profile (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (decision : (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) → (credential : RegistrationNativeMldsa.Credential source) →
      RegistrationNativeExperiment.Public → (A × State (n := n) configuration created credential) → Bool) : StateT P ProbComp Bool :=
  fun previous => do
    let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng
    match returned : packet.val.1.ready with
    | none => pure (false, previous)
    | some ready =>
        (fun result => (decision ready.initial.created ready.initial.credential ready.initial.public result,
          (physical configuration ready.initial.created ready.initial.credential result.2).backend.2.1.1)) <$>
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
            configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode)
            (adversary ready.initial.public)).run
              (initial configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)

/-- Every original full initialized record mode/read observer has exactly its original profile probability and platform result after private root/test instrumentation. -/
theorem profile_source (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (decision : RegistrationNativeExperiment.Public →
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Outcome n KemSK R P (A × RegistrationNativeLedger.State) source → Bool) :
    profile configuration correct objects ensureInit serverEd identityIndex identifier rng bounds mode adversary
      (fun _ _ publication result => decision publication (embed ((result.1, result.2.1), physical configuration _ _ result.2))) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration
        identityIndex identifier rng bounds mode adversary decision := by
  funext previous
  unfold profile RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), possible⟩
    have actual := congrArg (Functor.map (fun output => (decision ready.initial.public output, output.2.2.1.1)))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.canonical configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode (adversary ready.initial.public)
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready rfl), []))
    have startup := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial_source
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready rfl
    dsimp only [initial] at startup
    rw [startup] at actual
    simpa only [initial, packet, embed, Functor.map_map] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile_source
