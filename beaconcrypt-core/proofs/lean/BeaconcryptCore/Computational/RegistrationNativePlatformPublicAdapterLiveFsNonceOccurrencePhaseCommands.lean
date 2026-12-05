-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhaseFinish

/-! Every actual typed command advances the phases of existing native owners on their same handles and positions. Fresh Create appends; Bundle and Finish derive their literal phase transitions internally, while other callbacks retain the actual owner list and all lower effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}
section Create
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- The actual raw Create appends its returned fresh owner and retains every old position literally. -/
theorem create_program_forward (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run before)) :
    OwnersAdvance owners result.1.2 := by
  simp only [Component.BeaconCreate.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨identity, afterIdentity⟩, _, ⟨⟨prekey, afterPrekey⟩, _,
    ⟨⟨born, afterBorn⟩, _, ⟨⟨worldOwner, afterWorld⟩, _, final⟩⟩⟩⟩ := supported
  subst result
  exact owners_advance_append owners _

/-- Actual Create commits that append-only owner result into the same reached complete native state. -/
theorem create_owner_forward (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before)) :
    OwnersAdvance before.1.1.beacons result.2.1.1.beacons := by
  let body : StateT (RegistrationNativeBeaconFrontend.State source) (StateT Env (ServiceM n source P KemSK))
      (RustM (Option Nat)) := fun owners environment =>
    (fun actual => (actual, environment)) <$> simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)
  have actual : Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId =
      beaconWork body := rfl
  have body_run (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
      (initial : State n source P KemSK) :
      (((body.run owners).run environment).run initial) =
        (fun actual => ((actual.1, environment), actual.2)) <$>
          (simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
            (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run initial := by
    change ((fun actual => (actual, environment)) <$>
      simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
        (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run initial = _
    simp only [StateT.run_map]
  rw [actual, beacon_work_run] at supported
  dsimp only at supported
  rw [body_run] at supported
  simp only [bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact create_program_forward setup checks representation created selected pairs publicKey challenge edPin mlPin keyId
    (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) original originalSupported
end Create

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- All twelve original typed cases derive their same-position forward phase transport internally. -/
theorem typed_query_owner_forward (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    OwnersAdvance before.2.1.1.beacons result.2.2.1.1.beacons := by
  cases query with
  | inl coin =>
    rw [typed_coin_owner_frame cfg rootIndex exposed coin before result supported]
    exact owners_advance_refl _
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact create_owner_forward cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge edPin mlPin keyId before.2 actual actualSupported
    | bundle index =>
      change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
        cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer index)).run before) at supported
      simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact bundle_owner_forward cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge cfg.writer index before.2 actual actualSupported
    | accept packet =>
      have frame := server_accept_observed_owner_lifetime cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet before result supported
      rw [frame.1]
      exact owners_advance_refl _
    | build handle application =>
      change result ∈ support ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
          cfg.reservePeer cfg.helper cfg.writer handle application)).run before) at supported
      simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      have frame := build_owner_provider_frame cfg.setup.source
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
          cfg.reservePeer cfg.helper cfg.writer handle application before.2 actual actualSupported
      rw [frame.1]
      exact owners_advance_refl _
    | finish index packet =>
      exact finish_observed_forward cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        rootIndex index packet before result supported
    | hmac key message =>
      simp only [Component.Commands.typedQueries, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact owners_advance_refl _
    | hash bytes =>
      simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      rw [world_query_owner_frame (.inr (.hash bytes)) before.2 actual actualSupported]
      exact owners_advance_refl _
    | serverSend key plaintext =>
      have frame := typed_server_send_owner_provider_frame cfg rootIndex exposed key plaintext before result supported
      rw [frame.1]
      exact owners_advance_refl _
    | serverRaw raw =>
      have frame := typed_server_raw_owner_provider_frame cfg rootIndex exposed raw before result supported
      rw [frame.1]
      exact owners_advance_refl _
    | beaconSend owner plaintext =>
      have frame := typed_beacon_send_owner_provider_frame cfg rootIndex exposed owner plaintext before result supported
      rw [frame.1]
      exact owners_advance_refl _
    | beaconRaw owner raw =>
      have frame := typed_beacon_raw_owner_provider_frame cfg rootIndex exposed owner raw before result supported
      rw [frame.1]
      exact owners_advance_refl _

/-- Arbitrary adaptive typed work composes the actual reached forward owners with every original reply. -/
theorem typed_program_owner_forward (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before)) :
    OwnersAdvance before.2.1.1.beacons result.2.2.1.1.beacons := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact owners_advance_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact owners_advance_trans before.2.1.1.beacons middle.2.1.1.beacons result.2.2.1.1.beacons
      (typed_query_owner_forward cfg rootIndex exposed query before (reply, middle) queried)
      (ih reply middle result continued)
end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_forward

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_append]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_forward]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_owner_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_owner_forward includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_trans]
