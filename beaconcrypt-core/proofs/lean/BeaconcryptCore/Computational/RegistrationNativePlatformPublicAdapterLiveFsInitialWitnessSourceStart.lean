-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceJoined
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceHonestRecipient

/-! The joined source/root companion starts at the same literal physical constructor and projects forward to the complete combined initial/read production run. All frozen and source-ordinal receipts are derived in that same initialized execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact same physical constructor initializes the joined root companion and the original combined clock model. -/
theorem joined_start (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    toClock configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned := rfl

/-- The complete joined companion projects forward to the same initialized actual source/clock execution with no caller correspondence premise. -/
theorem initialized_joined (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) (work : OracleComp Combined Value) :
    Prod.map id (toClock configuration ready.initial.created ready.initial.credential) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
        configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit)
        (simulateQ (production (source := source) (KemSK := KemSK)) work)).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
      configuration ready.initial.created ready.initial.credential bit) work).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) := by
  rw [joined_program, joined_start]

/-- The joined companion has precisely the full original initialized physical output, including actual source tape, frozen dispatch and clock. -/
theorem initialized_physical (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) (work : OracleComp Combined Value) :
    (fun result => RegistrationNativePlatformPublicAdapterSourceRuntime.embed (result.1,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical
        configuration ready.initial.created ready.initial.credential
        (toClock configuration ready.initial.created ready.initial.credential result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
        configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit)
        (simulateQ (production (source := source) (KemSK := KemSK)) work)).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter
        configuration ready.initial.created bit) work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready previous) := by
  have projected := congrArg (fun action => (fun result => RegistrationNativePlatformPublicAdapterSourceRuntime.embed (result.1,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical
      configuration ready.initial.created ready.initial.credential result.2)) <$> action)
    (initialized_joined configuration objects ensureInit serverEd identityIndex identifier rng previous correct packet ready returned bounds bit work)
  simp only [Functor.map_map] at projected
  have source := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program
    configuration ready.initial.created ready.initial.credential bit work
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.initial_source] at source
  exact projected.trans source

/-- A supported joined run supplies the literal same initialized current/frozen source carrier to every opening/owner-row theorem. -/
theorem joined_clock_support (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) (work : OracleComp Combined Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
      configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit)
      (simulateQ (production (source := source) (KemSK := KemSK)) work)).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    (result.1, toClock configuration ready.initial.created ready.initial.credential result.2) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
        configuration ready.initial.created ready.initial.credential bit) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
          configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)) := by
  rw [← initialized_joined configuration objects ensureInit serverEd identityIndex identifier rng previous correct packet ready returned bounds bit work,
    support_map]
  exact ⟨result, called, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_physical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_clock_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_clock_support
