-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
/-! Every supported initialized source execution refuses the retained sequence-one skipped-key read at the challenged Beacon receiver selected by its original physical-output witness. Consumption is derived through actual births and the same adaptive callback path. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

private theorem native_read_zero {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
    (crypto : Pqxdh.Crypto) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (held : BeaconWorld crypto before.server.world.world.1) (owner : Nat) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential
      (.skipped (.beacon owner) 1#u64) before = none := by
  cases found : before.beacons[owner]? with
  | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found]
  | some actual =>
    cases phase : before.server.world.world.1.owners[actual.worldOwner]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, found, phase]
    | some current =>
      cases current with
      | inactive tag => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, found, phase]
      | established shell kernel =>
        obtain ⟨sendOrigin, receiveOrigin, consumed⟩ := held actual.worldOwner shell kernel phase
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, found, phase,
          Option.bind_some, consumed_no_seq1 crypto sendOrigin receiveOrigin kernel consumed]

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

local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source

/-- The actual constructor's empty Beacon table and the complete combined challenge/read run establish consumed first receive positions internally. -/
theorem initialized_clock_zero (previous : P) (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)}) (ready : Ready)
    (returned : packet.val.1.ready = some ready) (bit : Bool) (work : OracleComp Combined A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler
        configuration ready.initial.created ready.initial.credential bit) work).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    LoggedConsumed configuration ready.initial.created ready.initial.credential result.2.1.1.1 := by
  apply clock_program_zero configuration ready.initial.created ready.initial.credential bit work
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned) result _ supported
  exact initialized_world_zero setup configuration.generator configuration.view configuration.views objects ensureInit serverEd
    configuration.mlGeneration configuration.edGetter configuration.mlGetter previous identityIndex identifier rng packet ready returned

/-- The only exported receiver read is selected by the accepted witness computed on the complete original physical output. -/
def BeaconReceiverSafe (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (output : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Output n source KemSK R P A) : Prop :=
  ∀ (w : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget),
    RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness setup.source wire budget output = some w →
    ∀ (value : A) (current : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R),
      output.1 = .ok (value, current) →
      RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views
        (.skipped (.beacon w.owner) 1#u64) current = none

include objects ensureInit serverEd in
/-- Every supported initialized original source execution satisfies the challenged Beacon receiver boundary, with no supplied consumption or source-correspondence premise. -/
theorem initialized_receiver_safe (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (previous : P) (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)}) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool) (work : OracleComp Combined A)
    (output : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Output n source KemSK R P A)
    (supported : output ∈ support (RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter
        configuration ready.initial.created bit) work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready previous))) :
    BeaconReceiverSafe configuration wire budget output := by
  let start := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  have projected := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program
    configuration ready.initial.created ready.initial.credential bit work start
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.initial_source] at projected
  rw [← projected, support_map] at supported
  obtain ⟨result, called, same⟩ := supported
  have held := initialized_clock_zero configuration objects ensureInit serverEd identityIndex identifier rng
    previous packet ready returned bit work result called
  intro w _selected value current returnedOutput
  have values : result.1 = value ∧
      RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical
          configuration ready.initial.created ready.initial.credential result.2) = current := by
    have exactReply := (congrArg Prod.fst same).trans returnedOutput
    exact Prod.mk.inj (RustM.ok.inj exactReply)
  rw [← values.2]
  have read := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.read_reply
    configuration ready.initial.created ready.initial.credential (.skipped (.beacon w.owner) 1#u64) result.2.1
  exact read.trans (native_read_zero setup.source.crypto ready.initial.created ready.initial.credential _ held w.owner)


#guard_full_output_values initialized_receiver_safe includes [initialized_clock_zero, clock_program_zero, logged_path_zero, finish_success_consumed, consumed_no_seq1, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_clock_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_clock_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconReceiverSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconReceiverSafe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_receiver_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_receiver_safe
