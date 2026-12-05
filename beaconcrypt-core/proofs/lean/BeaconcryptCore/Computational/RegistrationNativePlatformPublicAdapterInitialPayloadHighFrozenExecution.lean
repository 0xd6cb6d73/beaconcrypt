-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! Literal cold startup initializes the full high frozen-Carrier and authentication invariant internally. An existing selected token has an actual same-run successful Accept receipt and its complete chronological source witness, without a caller-provided snapshot or starting invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozenExecution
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

noncomputable def start (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration ready.initial.created ready.initial.credential :=
  let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator
    configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
      configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned
  ((⟨((ready.initial.state, previous), RegistrationNativePlatformPublicAdapterTypedAudit.empty), stored⟩, []), {}, none)

/-- The initialized complete high client derives its actual reached source roots and full positions through every original secrecy service and adaptive disclosure. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration ready.initial.created ready.initial.credential
        ready.initial.public.serverKeyId bounds bit) work).run
          (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.Invariant configuration ready.initial.created ready.initial.credential result.2 := by

  apply RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.program configuration ready.initial.created ready.initial.credential
    ready.initial.public.serverKeyId bounds bit work
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) result _ supported
  constructor
  · change RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.Covered
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty ready.initial.state.server.sessions
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization.sessions setup configuration.generator
      configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration previous identityIndex identifier rng packet ready returned]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.empty_covered
  · intro dispatch selected
    cases selected

/-- The actual cold high client connects every existing selected token to its own frozen Carrier and literal successful source-authentication event. -/
theorem initialized_lookup (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration ready.initial.created ready.initial.credential
        ready.initial.public.serverKeyId bounds bit) work).run
          (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.2.1.initial.selected = some dispatch)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (present : dispatch.before.tokens dispatch.session = some token) :
    ∃ frozen receipt, result.2.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects
        configuration ready.initial.created ready.initial.credential frozen ∧
      receipt.registration = token.registration ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.Witness frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty dispatch.session receipt := by
  have maintained := initialized configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result supported
  obtain ⟨frozen, receipt, stored, same, recorded, equal⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.lookup configuration ready.initial.created ready.initial.credential
      result.2 maintained.2 dispatch selected token present
  exact ⟨frozen, receipt, stored, same, equal,
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.empty_lookup frozen.2 dispatch.session receipt recorded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozenExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozenExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozenExecution.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozenExecution.initialized_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozenExecution.initialized_lookup
