-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconFinishObserved

/-! Actual Finish preparation, agreement and post-processing preserve private owner-handle identities. -/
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

private theorem bm_pure_handles (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rfl

/-- Pre-transition failures keep handles, while the active branch changes only the same owner's phase. -/
theorem finish_prepare_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepare setup index packet owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  change result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact bm_pure_handles _ owners environment before result supported
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      exact bm_pure_handles _ owners environment before result supported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact bm_pure_handles _ owners environment before result supported
    | established completed =>
      simp only [found, phase] at supported
      exact bm_pure_handles _ owners environment before result supported
    | aborted control =>
      simp only [found, phase] at supported
      exact bm_pure_handles _ owners environment before result supported
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact bm_pure_handles _ owners environment before result supported
      | div =>
        simp only [found, phase, aborted] at supported
        exact bm_pure_handles _ owners environment before result supported
      | ok control =>
        simp only [found, phase, aborted] at supported
        rcases prepareActive_owners setup index owner oneTime pending control packet owners environment before result supported
          with kept | ⟨_, restored⟩
        · rw [kept]
          simp only [found]
          exact owner_handles_map_set owners index owner _ found rfl
        · rw [restored]
          simp only [found]
          exact owner_handles_map_set owners index owner _ found rfl

/-- Every actual opening/install/rejection poststate retains the entering ordered handles. -/
theorem finish_post_handles (kdf : FixedHkdfSha512NoSaltSource) (index : Nat)
    (owner : Owner source) (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.post kdf index owner ready owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  rcases post_owners kdf index owner ready owners environment before result supported with same | ⟨completed, same⟩
  · rw [same]
  · rw [same]
    cases found : owners[index]? with
    | none => rfl
    | some current => exact owner_handles_map_set owners index current _ found rfl

/-- A real observed-work lift preserves both detached local owner handles and all lower effects. -/
theorem finish_base_handles
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconBase work owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  simp only [Component.BeaconFinish.beaconBase, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
variable (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The original journal-before-ordinary-driver path keeps the same detached owner handles. -/
theorem finish_old_handles (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  change result ∈ support ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.beaconOld, Component.BeaconFinish.agreementJournal,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, pure_bind] at supported
  exact finish_base_handles _ owners _ before result supported

/-- Both original root and ordinary driver query cases retain actual local owner handles. -/
theorem finish_driver_handles (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  cases query with
  | inl query => exact finish_base_handles _ owners environment before result supported
  | inr query => exact finish_old_handles setup selected pairs publicKey challenge exposed owner oneTime query owners environment before result supported

private theorem bm_program_handles {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (Component.InitialOpening.BeaconM n source P KemSK))
    (frames : ∀ query owners environment before result,
      result ∈ support ((((implementation query).run owners).run environment).run before) →
      result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle)
    (work : OracleComp spec A) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ implementation work).run owners).run environment).run before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value => exact bm_pure_handles value owners environment before result supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨⟨reply, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
    exact (ih reply nextOwners nextEnvironment nextBefore result continued).trans
      (frames query owners environment before (((reply, nextOwners), nextEnvironment), nextBefore) queried)

/-- Every actual full Finish callback derives its ordered-handle frame internally. -/
theorem finish_handler_handles (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle := by
  rcases query with unitQuery | ⟨savedOwner, scalar, query⟩
  · cases unitQuery
    exact finish_prepare_handles setup index packet owners environment before result supported
  · cases query with
    | inl query => exact finish_driver_handles setup selected pairs publicKey challenge exposed savedOwner scalar rootIndex query owners environment before result supported
    | inr ready => exact finish_post_handles setup.source index savedOwner ready owners environment before result supported

/-- The complete original adaptive Finish body retains the same ordered private handles. -/
theorem finish_body_handles (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before)) :
    result.1.1.2.map Owner.kemHandle = owners.map Owner.kemHandle :=
  bm_program_handles _ (finish_handler_handles setup selected pairs publicKey challenge exposed rootIndex index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client owners environment before result supported

/-- Observed Finish uses the actual reached owners in its current native rejoin. -/
theorem finish_observed_handles (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    result.2.2.1.1.beacons.map Owner.kemHandle = before.2.1.1.beacons.map Owner.kemHandle := by
  rw [Component.BeaconFinish.observed_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_body_handles setup selected pairs publicKey challenge exposed rootIndex index packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) original originalSupported

/-- The actual public Finish preserves private owner-handle identities on every returned outcome. -/
theorem finish_owner_handles_map (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    result.2.1.1.beacons.map Owner.kemHandle = before.1.1.beacons.map Owner.kemHandle := by
  rw [Component.BeaconFinish.finish_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_observed_handles setup selected pairs publicKey challenge exposed rootIndex index packet ([], before) original originalSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles_map

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_base_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_run]
