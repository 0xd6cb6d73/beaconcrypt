-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorHigh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! Literal cold construction, actual source registration and all later high callbacks establish a current Server send counter of at least one. An admitted ordinary Server send therefore uses wire sequence at least two. These are source operational facts, with all actual private histories retained, rather than a cryptographic bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution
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


open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution (start)
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration (Invariant)
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild (SourceFloor)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal cold startup discharges the floor internally from its actual empty peer map. -/
theorem cold (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    Invariant configuration ready.initial.created ready.initial.credential
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned).1 := by
  have covered := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
      previous identityIndex identifier rng packet ready returned
  intro server present key peer selected
  obtain ⟨origin, impossible⟩ := covered.1.1 server present key peer selected
  change none = some origin at impossible
  cases impossible

/-- The actual initialized full high experiment preserves the floor without any starting-world, root or post-kernel premise. -/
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
    Invariant configuration ready.initial.created ready.initial.credential result.2.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorHigh.program configuration ready.initial.created ready.initial.credential
    ready.initial.public.serverKeyId bounds bit work
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) result
        (cold configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) supported

/-- Every current source Server kernel reached by the initialized full high client has already consumed the registration sequence. -/
theorem initialized_source (previous : P)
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
    SourceFloor configuration.views 1
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration ready.initial.created ready.initial.credential result.2.1).server :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.source_floor setup configuration.view configuration.views
    ready.initial.created ready.initial.credential result.2.1.1.1.1 result.2.1.1.2.base 1
      (initialized configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result supported)

include objects serverEd in
/-- The literal initialized source program has the same floor on every normal returned object store, with its original private histories and backend. -/
theorem source_program (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Spec (source := source) (KemSK := KemSK)) A)
    (answer : A) (current : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (backend : RegistrationNativePlatformSdkReification.Backend n KemSK ×
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.Platform
        (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))
    (supported : (.ok (answer, current), backend) ∈ support
      (run (simulateQ
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceHandler configuration ready.initial.created
          ready.initial.public.serverKeyId bounds bit) work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution.initial packet.val.2 ready previous))) :
    SourceFloor configuration.views 1 current.server := by
  have law := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.program configuration ready.initial.created ready.initial.credential
    ready.initial.public.serverKeyId bounds bit work
      (start configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineageExecution.initial_source
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned] at law
  rw [← law, support_map] at supported
  obtain ⟨result, reached, same⟩ := supported
  have bounded := initialized_source configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result reached
  have fields := congrArg Prod.snd (RustM.ok.inj (congrArg Prod.fst same))
  change RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration ready.initial.created ready.initial.credential result.2.1 = current at fields
  rw [← fields]
  exact bounded

/-- A current nonexhausted ordinary Server source send starts at wire sequence two or later; sequence one belongs to registration. -/
theorem ordinary_server (previous : P)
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
    (peer : U64) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.serverPeer peer)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration ready.initial.created ready.initial.credential result.2.1) = some kernel)
    (context : RawCtxSourceSend.SealContext)
    (active : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) :
    ∃ pending, RawCtxSourceSend.beginSend kernel context = .SendKdfRequested pending ∧ 2 ≤ pending.sequence.val := by
  have bounded := initialized_source configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result supported
  have floor := bounded peer kernel selected
  obtain ⟨pending, began, _, _, _, _, _, advanced, _, _⟩ := RawCtxSourceSend.beginSend_fields kernel context active
  exact ⟨pending, began, by omega⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.initialized_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.initialized_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.ordinary_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorExecution.ordinary_server
