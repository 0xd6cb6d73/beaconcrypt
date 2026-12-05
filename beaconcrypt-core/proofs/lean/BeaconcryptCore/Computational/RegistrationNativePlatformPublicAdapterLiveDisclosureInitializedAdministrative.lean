-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationVacancy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer
/-! The actual caller-RNG cold constructor and full administrative source prefix jointly retain a real vacant Server peer store. Startup and callback contracts are the original configured local interfaces; no empty native state, vacancy or complete-source equality is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializedAdministrative
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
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
include objects ensureInit serverEd

/-- Every supported actual cold administrative prefix has a genuine Server whose complete peer table remains empty, deriving vacancy internally. -/
theorem program (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.Allowed)
    (result : (A × RegistrationNativeExperiment.State n KemSK source) × P)
    (supported : result ∈ support (((simulateQ
      (RegistrationNativePlatformExtractedExperiment.handler (n := n) setup checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation ready.initial.created source ready.initial.credential
        configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)) work).run ready.initial.state).run previous)) :
    ∃ server, result.1.2.server.world.world.1.server = some server ∧ ∀ key, server.records.server.peers key = none := by
  obtain ⟨server, found, empty, _sourceEmpty⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationVacancy.initialized setup configuration.generator configuration.view
      configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
      previous identityIndex identifier rng packet ready returned
  have retained := RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.program setup configuration
    ready.initial.created ready.initial.credential work allowed ready.initial.state previous result supported
  exact ⟨server, retained.trans found, empty⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializedAdministrative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializedAdministrative.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializedAdministrative.program
