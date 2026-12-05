-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentStartup

/-! The actual constructor and its same-packet startup continuation establish the native owner range internally; an arbitrary supplied Ready is not assumed empty. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open AdapterPublicWrapperState AdapterPublicWrapperStorage
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Cold copies the actual supplied owner list; emptiness is a local constructor obligation, not a premise about arbitrary Ready values. -/
theorem cold_owner_handles_of_empty (native : RegistrationNativeKemServerState.State n source) (previous : P)
    (empty : native.beacons = []) :
    OwnerHandles (cold (native, previous) : State n source P KemSK).1.1.beacons
      (cold (native, previous) : State n source P KemSK).1.2.1.1.keys.length := by
  change OwnerHandles native.beacons 0
  rw [empty]
  exact owner_handles_empty 0

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- The actual initialized constructor stores no Beacon owners, while retaining its actual self/pin/World. -/
theorem initialized_native_owners_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : MaterialView source KemSK) (identityIndex : Nat) (identifier : U64)
    (self : beaconcrypt_public_wrapper.server.Server) (pin : session.ServerAuthenticationPin)
    (world : PqxdhRecordLiftWorld.State n) :
    (RegistrationNativeKemServerState.project
      (AdapterServerConstructorInitialized.initial setup view identityIndex identifier self pin world).state).beacons = [] := rfl

/-- The exact initialized constructor supplies cold's empty-owner obligation internally for the same complete returned World. -/
theorem initialized_owner_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : MaterialView source KemSK) (identityIndex : Nat) (identifier : U64)
    (self : beaconcrypt_public_wrapper.server.Server) (pin : session.ServerAuthenticationPin)
    (world : PqxdhRecordLiftWorld.State n) (previous : P) :
    OwnerHandles
      (cold (RegistrationNativeKemServerState.project
        (AdapterServerConstructorInitialized.initial setup view identityIndex identifier self pin world).state, previous) : State n source P KemSK).1.1.beacons
      (cold (RegistrationNativeKemServerState.project
        (AdapterServerConstructorInitialized.initial setup view identityIndex identifier self pin world).state, previous) : State n source P KemSK).1.2.1.1.keys.length :=
  cold_owner_handles_of_empty _ previous (initialized_native_owners_empty setup view identityIndex identifier self pin world)

section Finish
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
variable {R Error : Type}
variable [AdapterServerConstructorPrimitive.Standard]
variable [generators : AdapterBeaconConstructorRequestMonad.Operations
  (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]
variable [localOps : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]
variable [crypto : CryptoOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]
variable [children : ChildOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp))]

omit [AdapterServerConstructorPrimitive.Standard] generators children in
/-- A Ready actually returned by the original stateful finish has the constructor's empty native owner list. -/
theorem initialized_finish_owners_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : MaterialView source KemSK) (identityIndex : Nat) (identifier : U64)
    (self : beaconcrypt_public_wrapper.server.Server) (rng : R)
    (before : PqxdhRecordLiftWorld.State n)
    (result : Option (AdapterServerConstructorInitialized.Ready n KemSK R source) × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : result ∈ support ((AdapterServerConstructorInitialized.finish setup view identityIndex identifier self rng).run before))
    (returned : result.1 = some ready) :
    ready.initial.state.beacons = [] := by
  simp only [AdapterServerConstructorInitialized.finish, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨installed, _, ⟨outcome, reached⟩, _, rfl⟩ := supported
  cases outcome with
  | fail error => cases returned
  | div => cases returned
  | ok optional =>
    cases optional with
    | none => cases returned
    | some pin =>
      simp only [Option.some.injEq] at returned
      subst ready
      rfl
omit children in
/-- The original constructor runner only returns Ready values produced by its SAME actual finish branch. -/
theorem initialized_runner_owners_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : MaterialView source KemSK) (identityIndex : Nat) (identifier : U64)
    (generator : rand_core.TryCryptoRng R Error) (rng : R)
    (before : PqxdhRecordLiftWorld.State n)
    (result : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : result ∈ support ((AdapterServerConstructorRunner.run setup view identityIndex identifier generator rng).run before))
    (returned : result.1.ready = some ready) :
    ready.initial.state.beacons = [] := by
  simp only [AdapterServerConstructorRunner.run, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, afterCalled⟩, _, continued⟩ := supported
  cases outcome with
  | fail error =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    cases returned
  | div =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    cases returned
  | ok pair =>
    rcases pair with ⟨constructed, nextRng⟩
    cases constructed with
    | Err error =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      cases returned
    | Ok self =>
      simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at continued
      obtain ⟨⟨actualReady, afterFinish⟩, finished, rfl⟩ := continued
      exact initialized_finish_owners_empty setup view identityIndex identifier self nextRng
        afterCalled (actualReady, afterFinish) ready finished returned

end Finish

section Physical
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
variable {R Error : Type}
variable [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]

/-- Every Ready returned by the actual physical raw startup has the actual initializer's empty native owners. -/
theorem physical_ready_owners_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (result : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng))
    (returned : result.1.ready = some ready) :
    ready.initial.state.beacons = [] := by
  let : AdapterBeaconConstructorRequestMonad.Operations
      (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let : CryptoOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let : ChildOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  let : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  change result ∈ support ((AdapterServerConstructorRunner.run setup view identityIndex identifier generator rng).run
    PqxdhRecordLiftWorld.initial) at supported
  exact initialized_runner_owners_empty setup view identityIndex identifier generator rng
    PqxdhRecordLiftWorld.initial result ready supported returned

/-- The physical packet's SAME returned Ready internally establishes the actual cold owner range. -/
theorem physical_ready_owner_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (result : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng))
    (returned : result.1.ready = some ready) :
    OwnerHandles (cold (RegistrationNativeKemServerState.project ready.initial.state, previous) : State n source P KemSK).1.1.beacons
      (cold (RegistrationNativeKemServerState.project ready.initial.state, previous) : State n source P KemSK).1.2.1.1.keys.length := by
  apply cold_owner_handles_of_empty
  exact physical_ready_owners_empty setup generator view previous identityIndex identifier rng result ready supported returned
/-- The actual attached physical packet carries support of its SAME complete raw result, including its own Ready. -/
theorem physical_packet_owner_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (actual : {result // result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : actual.val.1.ready = some ready) :
    OwnerHandles
      (cold (RegistrationNativeKemServerState.project ready.initial.state, previous) : State n source P KemSK).1.1.beacons
      (cold (RegistrationNativeKemServerState.project ready.initial.state, previous) : State n source P KemSK).1.2.1.1.keys.length :=
  physical_ready_owner_handles setup generator view previous identityIndex identifier rng actual.val ready actual.property returned

variable [AdapterSealPrimitive.Operations]
variable {E A : Type} {budget : PqxdhDeploymentInterface.Budget}

/-- Actual supported packet startup supplies the local owner range for arbitrary adaptive Word work internally. -/
theorem physical_word_owner_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (actual : {result // result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : actual.val.1.ready = some ready)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) source KemSK) A)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run
      (cold (RegistrationNativeKemServerState.project ready.initial.state, previous)))) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length :=
  word_program_owner_handles cfg rootIndex target work _
    (physical_packet_owner_handles setup generator view previous identityIndex identifier rng actual ready returned) result supported

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_owner_handles_of_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_owner_handles_of_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_native_owners_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_native_owners_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_finish_owners_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_finish_owners_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_runner_owners_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_runner_owners_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owners_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owners_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_word_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_word_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_native_owners_empty excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_owner_handles_of_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_owner_handles_of_empty,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_native_owners_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_finish_owners_empty includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_runner_owners_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_finish_owners_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owners_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_runner_owners_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owners_empty,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_owner_handles_of_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_owner_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_word_owner_handles includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_owner_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_handles]
