-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverKey
/-! The actual successful constructor branch initializes an empty native Beacon list without getter equations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

section Constructor
variable {n : Nat} {I KemSK R : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable [localOps : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]
variable [crypto : CryptoOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]

/-- The actual finish branch constructs its OWN returned initial value with empty native Beacon rows. -/
theorem constructor_finish_beacons_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (identityIndex : Nat) (identifier : U64) (self : beaconcrypt_public_wrapper.server.Server) (rng : R)
    (before : PqxdhRecordLiftWorld.State n)
    (result : Option (AdapterServerConstructorInitialized.Ready n KemSK R source) × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (called : result ∈ support ((AdapterServerConstructorInitialized.finish setup view identityIndex identifier self rng).run before))
    (returned : result.1 = some ready) : ready.initial.state.beacons = [] := by
  unfold AdapterServerConstructorInitialized.finish at called
  obtain ⟨installed, installedSupported, rest⟩ := mem_support_bind_peel _ _ called
  obtain ⟨pinned, pinnedSupported, done⟩ := mem_support_bind_peel _ _ rest
  simp only [support_pure, Set.mem_singleton_iff] at done
  subst result
  rcases pinned with ⟨reply, world⟩
  cases reply with
  | fail error => cases returned
  | div => cases returned
  | ok optional =>
    cases optional with
    | none => cases returned
    | some pin =>
      cases returned
      rfl

variable {Error : Type}
variable [AdapterServerConstructorPrimitive.Standard]
variable [generators : AdapterBeaconConstructorRequestMonad.Operations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]

/-- All actual constructor outcomes retain the empty native Beacon coordinate of an OWN returned Ready. -/
theorem constructor_run_beacons_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (identityIndex : Nat) (identifier : U64) (generator : rand_core.TryCryptoRng R Error) (rng : R)
    (before : PqxdhRecordLiftWorld.State n)
    (result : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (called : result ∈ support ((AdapterServerConstructorRunner.run setup view identityIndex identifier generator rng).run before))
    (returned : result.1.ready = some ready) : ready.initial.state.beacons = [] := by
  simp only [AdapterServerConstructorRunner.run, StateT.run_bind] at called
  obtain ⟨constructed, constructorSupported, rest⟩ := mem_support_bind_peel _ _ called
  rcases constructed with ⟨reply, world⟩
  cases reply with
  | fail error =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at rest
    subst result
    cases returned
  | div =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at rest
    subst result
    cases returned
  | ok outcome =>
    rcases outcome with ⟨reply, nextRng⟩
    cases reply with
    | Err error =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at rest
      subst result
      cases returned
    | Ok self =>
      simp only [StateT.run_bind] at rest
      obtain ⟨finished, finishSupported, done⟩ := mem_support_bind_peel _ _ rest
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at done
      subst result
      exact constructor_finish_beacons_empty setup view identityIndex identifier self nextRng world finished ready finishSupported returned

end Constructor

section Physical
variable {n : Nat} {I KemSK R Error P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]

/-- The original physical packet and its OWN returned Ready supply the empty native Beacon coordinate internally. -/
theorem physical_beacons_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) : ready.initial.state.beacons = [] := by
  let : AdapterBeaconConstructorRequestMonad.Operations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let : CryptoOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  exact constructor_run_beacons_empty setup view identityIndex identifier generator rng
    PqxdhRecordLiftWorld.initial packet.val ready packet.property returned

variable {E : Type} {checks : PqxdhServerAuthExperiment.Checks}
variable [PublicWrapperPlatform.Allocator]
variable [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK}

/-- SAME actual physical startup and original preparation internally establish the final captured-key assembly interface. -/
theorem physical_initial_key_alignment
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
      (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (budget : PqxdhDeploymentInterface.Budget) {Value : Type}
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P) (bit : Bool) :
    KeyAlignI (n := n) configuration budget adversary identityIndex identifier rng previous bit := by
  intro packet ready returned target prepared preparedSupport candidate roots result called held captured key found
  have empty := physical_beacons_empty setup configuration.generator configuration.view
    previous identityIndex identifier rng packet ready returned
  have coordinates := prepared_key_coordinates setup budget.create target.2 prepared preparedSupport
  have within : target.2.val < prepared.pairs.length := by
    rw [coordinates.1]
    exact target.2.isLt
  have reached := initial_program_cold_key configuration ready.initial.created ready.initial.credential
    target.2.val prepared.pairs prepared.publicKey prepared.challenge candidate target.1.val
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy ready.initial.created ready.initial.credential target)
    (some target.2.val) bit (adversary ready.initial.public)
    (RegistrationNativeKemServerState.project ready.initial.state, previous) ∅ roots
    (by change ready.initial.state.beacons = []; exact empty) within coordinates.2 result
    (by simpa only [libClientI, coldProduct] using called)
  exact reached.2 held captured key found

end Physical
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_run_beacons_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_finish_beacons_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_beacons_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_run_beacons_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_key_alignment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.prepared_key_coordinates, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_beacons_empty, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_cold_key]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_finish_beacons_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_finish_beacons_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_run_beacons_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.constructor_run_beacons_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_beacons_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_beacons_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_key_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_key_alignment
