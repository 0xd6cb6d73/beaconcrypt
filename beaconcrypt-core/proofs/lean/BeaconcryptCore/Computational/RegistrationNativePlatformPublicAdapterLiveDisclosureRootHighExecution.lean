-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! The literal cold constructor establishes source/root clock agreement and actual authentication coverage internally. The full initialized high root-collector profile has the exact canonical source profile as its source marginal, including constructor refusal and all public observations. These are operational correspondence facts, not confidentiality bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution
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


local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
noncomputable def emptyBook : Book := (⟨PqxdhJointDhExtractFamily.empty, []⟩, [])

noncomputable def start (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration ready.initial.created ready.initial.credential :=
  let initial := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.start configuration objects ensureInit serverEd
    identityIndex identifier rng previous packet ready returned
  ((initial.1, emptyBook, {}), initial.2.1, initial.2.2)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal same cold constructor initializes this extended model with its exact source Base, private ledger and empty root Book/trace. -/
theorem initial_source (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration ready.initial.created ready.initial.credential
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.initial packet.val.2 ready previous :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initial_source
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Cold source/root clocks and token authentication coverage follow from the actual constructor, with no supplied empty-state premise. -/
theorem cold (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.Invariant configuration ready.initial.created ready.initial.credential
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) := by
  constructor
  · rfl
  · change RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.Covered
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty ready.initial.state.server.sessions
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization.sessions setup configuration.generator
      configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration previous identityIndex identifier rng packet ready returned]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.empty_covered

/-- The initialized full high interface internally maintains the actual common source/root clock and complete authentication history through all adaptive public operations and reads. -/
theorem initialized (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.Invariant configuration ready.initial.created ready.initial.credential result.2 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.program configuration ready.initial.created ready.initial.credential correct
    ready.initial.public.serverKeyId bounds bit work
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) result
      (cold configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) supported

/-- Erasing the private root Book and demand receipts gives the literal initialized high source program, with the actual constructor state and all source outcomes retained. -/
theorem initialized_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A) :
    (fun result => embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical
      configuration ready.initial.created ready.initial.credential result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler
        configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit) work).run
          (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
    run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceHandler
      configuration ready.initial.created ready.initial.public.serverKeyId bounds bit) work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.initial packet.val.2 ready previous) := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_source configuration
    ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit work
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)
  rw [initial_source configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned] at actual
  exact actual

abbrev Output := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.Output
  (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) (A := A)

noncomputable def profile (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (decision : ∀ (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
      (credential : RegistrationNativeMldsa.Credential source), RegistrationNativeExperiment.Public →
      (A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential) → Bool) :
    StateT P ProbComp Bool := fun previous => do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match returned : packet.val.1.ready with
  | none => pure (false, previous)
  | some ready =>
    (fun result => (decision ready.initial.created ready.initial.credential ready.initial.public result,
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical
        configuration ready.initial.created ready.initial.credential result.2).backend.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler
        configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit)
          (adversary ready.initial.public)).run
            (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)

noncomputable def commonProfile (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public → Output (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) (A := A) → Bool) :
    StateT P ProbComp Bool :=
  profile configuration objects ensureInit serverEd identityIndex identifier rng correct bounds bit adversary
    (fun created credential observed result => decision observed
      (embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential result.2)))

include objects serverEd in
/-- The private source-call collector has the exact canonical initialized high experiment as its source marginal, including constructor refusal and every original disclosure/ledger outcome. -/
theorem common_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public → Output (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) (A := A) → Bool) :
    commonProfile configuration objects ensureInit serverEd identityIndex identifier rng correct bounds bit adversary decision =
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.profile configuration
        identityIndex identifier rng bounds bit adversary decision := by
  funext previous
  unfold commonProfile profile RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), possible⟩
    have actual := initialized_source configuration objects ensureInit serverEd identityIndex identifier rng correct
      previous packet ready rfl bounds bit (adversary ready.initial.public)
    have observed := congrArg (fun computation =>
      (fun output => (decision ready.initial.public output, output.2.2.1.1)) <$> computation) actual
    simp only [Functor.map_map] at observed
    exact observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initialized_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.initialized_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.common_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.common_source
