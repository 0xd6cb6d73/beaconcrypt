-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhaseBundle

/-! Actual Finish preparation and installation advance owner phases on their same handle and list position. The complete adaptive body supplies these local facts internally and retains every lower state and failure outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open PqxdhJointKdfGame
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem finish_pure_forward (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact owners_advance_refl owners

/-- Pre-transition failures retain phases; the actual active branch sets the same position to terminal Aborted. -/
theorem finish_prepare_forward (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepare setup index packet owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  change result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact finish_pure_forward _ owners environment before result supported
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      exact finish_pure_forward _ owners environment before result supported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact finish_pure_forward _ owners environment before result supported
    | established completed =>
      simp only [found, phase] at supported
      exact finish_pure_forward _ owners environment before result supported
    | aborted control =>
      simp only [found, phase] at supported
      exact finish_pure_forward _ owners environment before result supported
    | initSent pending scalar =>
      cases abortedResult : pending.aborted_state with
      | fail error =>
        simp only [found, phase, abortedResult] at supported
        exact finish_pure_forward _ owners environment before result supported
      | div =>
        simp only [found, phase, abortedResult] at supported
        exact finish_pure_forward _ owners environment before result supported
      | ok aborted =>
        simp only [found, phase, abortedResult] at supported
        rcases prepareActive_owners setup index owner scalar pending aborted packet owners environment before result supported
          with kept | ⟨_, restored⟩
        · rw [kept]
          exact owners_advance_phase_update owners index (.aborted aborted)
            (fun current _ => phase_rank_le_two current.phase)
        · rw [restored]
          exact owners_advance_phase_update owners index owner.phase
            (fun current atIndex => by rw [found] at atIndex; cases atIndex; exact Nat.le_refl _)

/-- Every actual opening/install/rejection poststate retains phases or sets the same position to terminal Established. -/
theorem finish_post_forward (kdf : FixedHkdfSha512NoSaltSource) (index : Nat)
    (owner : Owner source) (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.post kdf index owner ready owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  obtain same | ⟨completed, changed⟩ := post_owners kdf index owner ready owners environment before result supported
  · rw [same]
    exact owners_advance_refl owners
  · rw [changed]
    exact owners_advance_phase_update owners index
      (.established ⟨completed.control, completed.binding, completed.application⟩)
      (fun current _ => phase_rank_le_two current.phase)

/-- A real observed-work lift preserves both detached local owner phase ranks and all lower effects. -/
theorem finish_base_forward
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconBase work owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  simp only [Component.BeaconFinish.beaconBase, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact owners_advance_refl owners

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
variable (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The original journal-before-ordinary-driver path keeps the same detached owner phase ranks. -/
theorem finish_old_forward (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  change result ∈ support ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.beaconOld, Component.BeaconFinish.agreementJournal,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, pure_bind] at supported
  exact finish_base_forward _ owners _ before result supported

/-- Both original root and ordinary driver query cases retain actual local owner phase ranks. -/
theorem finish_driver_forward (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  cases query with
  | inl query => exact finish_base_forward _ owners environment before result supported
  | inr query => exact finish_old_forward setup selected pairs publicKey challenge exposed owner oneTime query owners environment before result supported

private theorem finish_program_forward {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (Component.InitialOpening.BeaconM n source P KemSK))
    (frames : ∀ query owners environment before result,
      result ∈ support ((((implementation query).run owners).run environment).run before) →
      OwnersAdvance owners result.1.1.2)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ implementation work).run owners).run environment).run before)) :
    OwnersAdvance owners result.1.1.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value => exact finish_pure_forward value owners environment before result supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨reply, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
    exact owners_advance_trans owners nextOwners result.1.1.2
      (frames query owners environment before (((reply, nextOwners), nextEnvironment), nextBefore) queried)
      (ih reply nextOwners nextEnvironment nextBefore result continued)

/-- Every actual full Finish callback derives its same-position forward relation internally. -/
theorem finish_handler_forward (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query owners environment before)) :
    OwnersAdvance owners result.1.1.2 := by
  rcases query with unitQuery | ⟨savedOwner, scalar, query⟩
  · cases unitQuery
    exact finish_prepare_forward setup index packet owners environment before result supported
  · cases query with
    | inl query => exact finish_driver_forward setup selected pairs publicKey challenge exposed savedOwner scalar rootIndex query owners environment before result supported
    | inr ready => exact finish_post_forward setup.source index savedOwner ready owners environment before result supported

/-- The complete original adaptive Finish body advances the same ordered private owners without decreasing a phase rank. -/
theorem finish_body_forward (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before)) :
    OwnersAdvance owners result.1.1.2 :=
  finish_program_forward _ (finish_handler_forward setup selected pairs publicKey challenge exposed rootIndex index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client owners environment before result supported

/-- Observed Finish uses the actual reached owners in its current native rejoin. -/
theorem finish_observed_forward (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    OwnersAdvance before.2.1.1.beacons result.2.2.1.1.beacons := by
  rw [Component.BeaconFinish.observed_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_body_forward setup selected pairs publicKey challenge exposed rootIndex index packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) original originalSupported

/-- The actual public Finish advances each existing same-handle position on every returned outcome. -/
theorem finish_owner_forward (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  rw [Component.BeaconFinish.finish_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_observed_forward setup selected pairs publicKey challenge exposed rootIndex index packet ([], before) original originalSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_forward

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_owners, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_phase_update]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_owners, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_phase_update]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_forward]
