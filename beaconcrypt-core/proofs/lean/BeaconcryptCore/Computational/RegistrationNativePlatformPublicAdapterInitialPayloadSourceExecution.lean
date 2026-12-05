-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt
/-! The same initialized current source initial-payload profile has a maintained SDK carrier throughout its adaptive execution. The constructor, every original callback, frozen challenge receipt, source stopping behavior and private application observations are transported internally. Only the private source-operation log is projected away. This operational theorem does not assume a whole-run correspondence and does not assert confidentiality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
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
variable (bit :Bool)
variable (adversary : RegistrationNativeExperiment.Public →
  OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
variable (decision : RegistrationNativeExperiment.Public →
  RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
    (RegistrationNativePlatformSdkReification.Backend n KemSK ×
      (P × Private R)) → Bool)

noncomputable def commonProfile : StateT P ProbComp Bool := fun previous => do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match returned : packet.val.1.ready with
  | none => pure (false, previous)
  | some ready =>
    let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator
      configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
      configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned
    let start : RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.State (n := n)
        configuration ready.initial.created ready.initial.credential :=
      (⟨((ready.initial.state, previous), RegistrationNativePlatformPublicAdapterTypedAudit.empty), stored⟩, {}, none)
    (fun result =>
      let output := embed (result.1, RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.physical
        configuration ready.initial.created ready.initial.credential result.2)
      (decision ready.initial.public output, output.2.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.handler
        configuration ready.initial.created ready.initial.credential bit) (adversary ready.initial.public)).run start

include objects serverEd in
/-- The actual initialized source execution and the internally maintained carrier model agree for every adaptive challenge client. -/
theorem common_source :
    commonProfile (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bit adversary decision =
      RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := n) configuration
        identityIndex identifier rng bit adversary
        (fun publication output => decision publication
          (RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.eraseOutcome output)) := by
  funext previous
  unfold commonProfile RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), supported⟩
    let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator
      configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
      configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready rfl
    let start : RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.State (n := n)
        configuration ready.initial.created ready.initial.credential :=
      (⟨((ready.initial.state, previous), RegistrationNativePlatformPublicAdapterTypedAudit.empty), stored⟩, {}, none)
    have initialized := RegistrationNativePlatformPublicAdapterInitializationPhysical.physical setup configuration.generator
      configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
      configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready rfl
    have physical : RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.physical
        configuration ready.initial.created ready.initial.credential start =
        RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.eraseStore
          (RegistrationNativePlatformPublicAdapterInitialPayloadExecution.initial world ready previous) := by
      change ({RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize
        (RegistrationNativePlatformPublicAdapterStore.erase stored.base.objects) with
        backend := ((RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize
          (RegistrationNativePlatformPublicAdapterStore.erase stored.base.objects)).backend.1,
          (RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize
            (RegistrationNativePlatformPublicAdapterStore.erase stored.base.objects)).backend.2, {})} :
          RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P × Private R)) = _
      rw [initialized]
      rfl
    have source := RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.program
      configuration ready.initial.created ready.initial.credential bit (adversary ready.initial.public) start
    have erased := RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.program
      configuration ready.initial.created bit (adversary ready.initial.public)
      (RegistrationNativePlatformPublicAdapterInitialPayloadExecution.initial world ready previous)
    rw [physical, ← erased] at source
    have observed := congrArg (fun computation =>
      (fun output => (decision ready.initial.public output, output.2.2.1)) <$> computation) source
    simp only [Functor.map_map] at observed
    exact observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.common_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.common_source
