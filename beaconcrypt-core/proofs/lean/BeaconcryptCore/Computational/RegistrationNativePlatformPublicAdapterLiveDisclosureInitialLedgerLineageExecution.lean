-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! Actual cold startup and the complete high initial/private-application/test/fresh/read experiment retain their own source root receipts and full directional material positions. The canonical source profile equals its internally maintained full-tape Carrier execution; no starting invariant or source/run/root equation is supplied by its caller. These are operational lineage facts, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual source constructor initializes this complete high model with its exact backend, empty legacy ledger, source tape and private initial/read traces. -/
theorem initial_source (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.physical configuration ready.initial.created ready.initial.credential
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.initial packet.val.2 ready previous := by
  let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup configuration.generator
    configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned
  have initialized := RegistrationNativePlatformPublicAdapterInitializationPhysical.physical setup configuration.generator
    configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned
  change ({RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize
    (RegistrationNativePlatformPublicAdapterStore.erase stored.base.objects) with
      backend := ((RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize
        (RegistrationNativePlatformPublicAdapterStore.erase stored.base.objects)).backend.1,
        ((RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize
          (RegistrationNativePlatformPublicAdapterStore.erase stored.base.objects)).backend.2, []), {})} :
          RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
            (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Platform
              (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) = _
  rw [initialized]
  rfl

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
    Invariant configuration ready.initial.created ready.initial.credential empty result.2.1 := by
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage.program configuration ready.initial.created ready.initial.credential
    ready.initial.public.serverKeyId bounds bit work
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) result empty _ supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
      previous identityIndex identifier rng packet ready returned

abbrev Output := RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
  (RegistrationNativePlatformSdkReification.Backend n KemSK ×
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Platform
      (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))

def Valid (output : Output (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) (A := A)) : Prop :=
  match output.1 with
  | .ok result => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source
      configuration.views (scan output.2.2.1.2 empty) result.2
  | .fail _ | .div => True

/-- The actual source objects returned by the initialized complete high experiment carry their own birth receipt and every directional material position. -/
theorem initialized_valid (previous : P)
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
    Valid configuration (embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.physical
      configuration ready.initial.created ready.initial.credential result.2)) := by
  have maintained := initialized configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded setup configuration.view configuration.views
    ready.initial.created ready.initial.credential result.2.1.1.1.1 result.2.1.1.2.base (scan result.2.1.2 empty) maintained

noncomputable def commonProfile (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public →
      Output (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) (A := A) → Bool) :
    StateT P ProbComp Bool := fun previous => do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match returned : packet.val.1.ready with
  | none => pure (false, previous)
  | some ready =>
    (fun result =>
      let output := embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.physical
        configuration ready.initial.created ready.initial.credential result.2)
      (decision ready.initial.public output, output.2.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler
        configuration ready.initial.created ready.initial.credential ready.initial.public.serverKeyId bounds bit) (adversary ready.initial.public)).run
          (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)

include objects serverEd in
/-- The complete canonical initialized high source profile is exactly the same internally maintained Carrier run, with all actual legacy ledger and disclosure timing retained. -/
theorem common_source (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public →
      Output (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) (A := A) → Bool) :
    commonProfile configuration objects ensureInit serverEd identityIndex identifier rng bounds bit adversary decision =
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.profile configuration
        identityIndex identifier rng bounds bit adversary decision := by
  funext previous
  unfold commonProfile RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    let packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)} :=
      ⟨(⟨constructor, some ready⟩, world), possible⟩
    have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.program configuration ready.initial.created ready.initial.credential
      ready.initial.public.serverKeyId bounds bit (adversary ready.initial.public)
        (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready rfl)
    rw [initial_source configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready rfl] at actual
    have observed := congrArg (fun computation =>
      (fun output => (decision ready.initial.public output, output.2.2.1.1)) <$> computation) actual
    simp only [Functor.map_map] at observed
    exact observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initialized_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initialized_valid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.common_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.common_source
