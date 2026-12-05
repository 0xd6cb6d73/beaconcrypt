-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerDriverAtomPhase

/-! Actual typed commands extend the provider keys and retain any already present challenge phase on their full reached state. Create appends its real sampled keypair; Bundle retains its provider through the actual restricted program. Every remaining callback is supplied by the previously proved actual branch, without a final caller lifetime or frame promise. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Actual Create preserves the full provider lifetime through its SAME seeds, keypair and World-owner allocation. -/
theorem create_program_provider_lifetime (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [Component.BeaconCreate.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨identity, afterIdentity⟩, identitySupported,
    ⟨⟨prekey, afterPrekey⟩, prekeySupported,
    ⟨⟨born, afterBorn⟩, bornSupported,
    ⟨⟨worldOwner, afterWorld⟩, worldSupported, final⟩⟩⟩⟩ := supported
  subst result
  have identityFrame := create_coins_provider_frame setup checks representation created selected pairs publicKey challenge
    PqxdhJointIdentity.sampleSeed before (identity, afterIdentity) identitySupported
  have prekeyFrame := create_coins_provider_frame setup checks representation created selected pairs publicKey challenge
    PqxdhJointGapDh.sampleScalar afterIdentity (prekey, afterPrekey) prekeySupported
  have worldFrame := world_provider_frame (.inr (.appendOwner keyId edPin .fresh)) afterBorn (worldOwner, afterWorld) worldSupported
  have bornLifetime := component_provider_extends setup selected pairs publicKey challenge false
    (.inr (.inl .create)) afterPrekey (born, afterBorn) bornSupported
  have oldProvider : afterPrekey.1.2.1 = before.1.2.1 :=
    (congrArg Prod.fst prekeyFrame).trans (congrArg Prod.fst identityFrame)
  have worldProvider : afterWorld.1.2.1 = afterBorn.1.2.1 := congrArg Prod.fst worldFrame
  rw [worldProvider, ← oldProvider]
  exact bornLifetime

/-- Actual Create rejoins its returned owner list into the SAME reached provider and preserves that lifetime. -/
theorem create_provider_lifetime (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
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
  exact create_program_provider_lifetime setup checks representation created selected pairs publicKey challenge edPin mlPin keyId
    (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) original originalSupported

private theorem allowed_provider_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (allowed : spec.Domain → Prop)
    (frames : ∀ query, allowed query → ∀ before result,
      result ∈ support ((implementation query).run before) → result.2.1.2 = before.1.2)
    (work : OracleComp spec A) (queries : AllQueriesSatisfy work allowed)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) : result.2.1.2 = before.1.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    have allowedHead := (allQueriesSatisfy_query_bind_iff _ _ _).mp queries
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply (allowedHead.2 reply) middle result continued).trans
      (frames query allowedHead.1 before (reply, middle) queried)

/-- The real Bundle program and current rejoin retain its provider on every original result branch. -/
theorem bundle_provider_frame
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (before : State n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before)) :
    result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  have frame := allowed_provider_program
    (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
    RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed
    (bundle_handler_provider_frame setup checks representation created selected pairs publicKey challenge writer)
    ((Component.BeaconBundle.program setup index).run (maskNative before.1.1).beacons)
    (Component.BeaconBundle.program_queries setup index (maskNative before.1.1).beacons)
    ((maskNative before.1.1, before.1.2), before.2) original originalSupported
  exact congrArg Prod.fst frame

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Every actual typed command supplies its original all-state provider lifetime internally. -/
theorem typed_query_provider_lifetime (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases query with
  | inl coin =>
    simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    have frame := world_provider_frame (.inl coin) before.2 actual actualSupported
    rw [frame]
    exact provider_extends_refl _
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact create_provider_lifetime cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge edPin mlPin keyId before.2 actual actualSupported
    | bundle owner =>
      change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
        cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)).run before) at supported
      simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      rw [bundle_provider_frame cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge cfg.writer owner before.2 actual actualSupported]
      exact provider_extends_refl _
    | accept packet =>
      exact (server_accept_observed_owner_lifetime cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet before result supported).2
    | build handle application =>
      change result ∈ support ((Component.Commands.liftObserved (_ <$> Build.build cfg.setup.source
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
          cfg.reservePeer cfg.helper cfg.writer handle application)).run before) at supported
      simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      have frame := build_owner_provider_frame cfg.setup.source
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
        cfg.reservePeer cfg.helper cfg.writer handle application before.2 actual actualSupported
      rw [frame.2]
      exact provider_extends_refl _
    | finish owner packet =>
      exact finish_observed_provider_lifetime cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        rootIndex owner packet before result supported
    | hmac key message =>
      simp only [Component.Commands.typedQueries, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact provider_extends_refl _
    | hash bytes =>
      simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      have frame := world_provider_frame (.inr (.hash bytes)) before.2 actual actualSupported
      rw [frame]
      exact provider_extends_refl _
    | serverSend key plaintext =>
      have frame := typed_server_send_owner_provider_frame cfg rootIndex exposed key plaintext before result supported
      rw [frame.2]
      exact provider_extends_refl _
    | serverRaw raw =>
      have frame := typed_server_raw_owner_provider_frame cfg rootIndex exposed raw before result supported
      rw [frame.2]
      exact provider_extends_refl _
    | beaconSend owner plaintext =>
      have frame := typed_beacon_send_owner_provider_frame cfg rootIndex exposed owner plaintext before result supported
      rw [frame.2]
      exact provider_extends_refl _
    | beaconRaw owner raw =>
      have frame := typed_beacon_raw_owner_provider_frame cfg rootIndex exposed owner raw before result supported
      rw [frame.2]
      exact provider_extends_refl _

/-- Arbitrary adaptive actual typed programs preserve lifetime through the SAME full reached intermediate states. -/
theorem typed_program_provider_lifetime (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact provider_extends_trans _ _ _
      (typed_query_provider_lifetime cfg rootIndex exposed query before (reply, middle) queried)
      (ih reply middle result continued)
end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_provider_lifetime

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_provider_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_owner_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_provider_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_program_provider_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_provider_lifetime, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans]
