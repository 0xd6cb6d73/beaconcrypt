-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerPreservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! Successful-session authentication receipts are derived from actual source Accept callbacks and retained through the complete high initial/test/fresh/live experiment. Their ordinals count actual callback openings, independently of rejected outer attempts or live reads. The actual cold constructor discharges the starting token coverage internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication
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
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep (Invariant)

/-- Actual token-authentication coverage is retained through every original high secrecy callback and live-read-dependent continuation. -/
theorem program (seed : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.State)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High)
    (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler
      configuration created credential serverKid bounds bit) work).run before)) :
    Invariant configuration created credential seed result.2.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerPreservation.program configuration created credential
    (Invariant configuration created credential seed)
    (fun query previous next reply valid actual => RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.query
      configuration created credential query previous next reply seed valid actual)
    serverKid bounds bit work before result prior supported

/-- An authenticated successful-session receipt survives subsequent consuming Build, later accepts and arbitrary original test/fresh/live operations. -/
theorem retained (seed : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.State)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High)
    (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler
      configuration created credential serverKid bounds bit) work).run before))
    (handle : Nat) (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (recorded : (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan before.1.2 seed).tokens handle = some receipt) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan result.2.1.2 seed).tokens handle = some receipt := by
  apply (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerPreservation.program configuration created credential
    (fun current => Invariant configuration created credential seed current ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan current.2 seed).tokens handle = some receipt)
    (fun query previous next reply valid actual => ⟨
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.query configuration created credential
        query previous next reply seed valid.1 actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.retained configuration created credential
        query previous next reply seed valid.1 actual handle receipt valid.2⟩)
    serverKid bounds bit work before result ⟨prior, recorded⟩ supported).2

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty)


/-- The actual initialized complete high experiment derives its own successful-session authentication receipts and original callback times. -/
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
          (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.start configuration objects ensureInit serverEd
            identityIndex identifier rng previous packet ready returned))) :
    Invariant configuration ready.initial.created ready.initial.credential
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty result.2.1 := by
  apply program configuration ready.initial.created ready.initial.credential
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty ready.initial.public.serverKeyId bounds bit work
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.start configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned) result _ supported
  unfold Invariant
  change RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.Covered
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty ready.initial.state.server.sessions
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization.sessions setup configuration.generator
    configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration previous identityIndex identifier rng packet ready returned]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.empty_covered

/-- Every actual retained source token after that initialized high run has its exact original successful Accept source receipt and callback ordinal. -/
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
          (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.start configuration objects ensureInit serverEd
            identityIndex identifier rng previous packet ready returned)))
    (handle : Nat) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (selected : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.physical configuration ready.initial.created ready.initial.credential result.2)).tokens handle = some token) :
    ∃ receipt, (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan result.2.1.2).tokens handle = some receipt ∧
      receipt.registration = token.registration :=
  RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.lookup configuration ready.initial.created ready.initial.credential
    result.2.1 RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty
    (initialized configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result supported)
      handle token selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.initialized_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerAuthentication.initialized_lookup
