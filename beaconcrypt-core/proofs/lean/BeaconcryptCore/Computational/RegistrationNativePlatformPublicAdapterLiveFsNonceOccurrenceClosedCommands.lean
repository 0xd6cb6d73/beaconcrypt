-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceClosedAccept

/-! The original Create and Bundle callbacks internally preserve the post-consumption closed session condition. Real seed draws, provider work, publication, owner/World rejoin and typed reply maps keep the same complete reached state without a caller freshness or frame promise. -/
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

/-- Actual World queries supply the session/provider frame internally for the local invariant. -/
theorem world_query_atom_sessions_closed (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries query).run before)) :
    AtomSessionsClosed result.2 := by
  have framed := world_query_session_provider_frame query before result supported
  exact atom_sessions_closed_frame before result.2 held framed.1 framed.2

/-- All actual exposed and unexposed provider branches preserve the same local session invariant. -/
theorem routed_atom_sessions_closed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    AtomSessionsClosed result.2 := by
  have framed := routed_session_provider_frame setup selected pairs publicKey challenge exposed query before result supported
  exact atom_sessions_closed_frame before result.2 held framed.1 framed.2

/-- Real Create seed draws retain the session invariant on the same actual complete result. -/
theorem create_coins_atom_sessions_closed (work : ProbComp A)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (simulateQ (fun query => (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inl query))) work)).run before)) :
    AtomSessionsClosed result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    have kept := world_query_atom_sessions_closed (.inl query) before held (reply, middle) queried
    exact ih reply middle kept result continued

/-- Every actual original Create branch supplies its own local session-invariant preservation. -/
theorem create_program_atom_sessions_closed
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : AtomSessionsClosed before)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run before)) :
    AtomSessionsClosed result.2 := by
  simp only [Component.BeaconCreate.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨identity, afterIdentity⟩, identitySupported,
    ⟨⟨prekey, afterPrekey⟩, prekeySupported,
    ⟨⟨born, afterBorn⟩, bornSupported,
    ⟨⟨worldOwner, afterWorld⟩, worldSupported, final⟩⟩⟩⟩ := supported
  subst result
  have identityHeld := create_coins_atom_sessions_closed setup checks representation created selected pairs publicKey challenge
    PqxdhJointIdentity.sampleSeed before held (identity, afterIdentity) identitySupported
  have prekeyHeld := create_coins_atom_sessions_closed setup checks representation created selected pairs publicKey challenge
    PqxdhJointGapDh.sampleScalar afterIdentity identityHeld (prekey, afterPrekey) prekeySupported
  have bornHeld := routed_atom_sessions_closed setup selected pairs publicKey challenge false
    (.inr (.inl .create)) afterPrekey prekeyHeld (born, afterBorn) bornSupported
  exact world_query_atom_sessions_closed (.inr (.appendOwner keyId edPin .fresh))
    afterBorn bornHeld (worldOwner, afterWorld) worldSupported

/-- Actual Create rejoins its returned owners into the SAME reached session list and provider. -/
theorem create_atom_sessions_closed (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before)) :
    AtomSessionsClosed result.2 := by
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
  exact create_program_atom_sessions_closed setup checks representation created selected pairs publicKey challenge edPin mlPin keyId
    (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) held original originalSupported


/-- The actual typed Create callback internally discharges its same-result session transport. -/
theorem typed_create_atom_sessions_closed [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : AtomSessionsClosed before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.create edPin mlPin keyId)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before)) :
    AtomSessionsClosed result.2.2 := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact create_atom_sessions_closed cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge edPin mlPin keyId before.2 held actual actualSupported

/-- Actual platform callbacks preserve the local session invariant through their real full returned state. -/
theorem platform_atom_sessions_closed (work : StateT P ProbComp A)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) : AtomSessionsClosed result.2 := by
  have framed := platform_session_provider_frame work before result supported
  exact atom_sessions_closed_frame before result.2 held framed.1 framed.2

private theorem allowed_closed_session_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (allowed : spec.Domain → Prop)
    (steps : ∀ query, allowed query → ∀ before,
      AtomSessionsClosed before → ∀ result, result ∈ support ((implementation query).run before) →
        AtomSessionsClosed result.2)
    (work : OracleComp spec A) (queries : AllQueriesSatisfy work allowed)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    AtomSessionsClosed result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    have allowedHead := (allQueriesSatisfy_query_bind_iff _ _ _).mp queries
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply (allowedHead.2 reply) middle
      (steps query allowedHead.1 before held (reply, middle) queried) result continued

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual Bundle callbacks preserve the session invariant on the allowed family supplied by its original program syntax. -/
theorem bundle_handler_atom_sessions_closed (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed query)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    AtomSessionsClosed result.2 := by
  rcases query with (query | query) | query
  · exact world_query_atom_sessions_closed query before held result supported
  · cases allowed
  · exact platform_atom_sessions_closed _ before held result supported

/-- The exact original Bundle program internally supplies every allowed query obligation, for arbitrary actual owners. -/
theorem bundle_program_atom_sessions_closed (owner : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : AtomSessionsClosed before)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
      ((Component.BeaconBundle.program setup owner).run owners)).run before)) :
    AtomSessionsClosed result.2 :=
  allowed_closed_session_program _ RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed
    (bundle_handler_atom_sessions_closed setup checks representation created selected pairs publicKey challenge writer)
    _ (Component.BeaconBundle.program_queries setup owner owners) before held result supported

/-- Actual Bundle rejoins returned owners and World into the SAME reached native session list and provider. -/
theorem bundle_atom_sessions_closed (owner : Nat) (before : State n source P KemSK)
    (held : AtomSessionsClosed before)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer owner).run before)) :
    AtomSessionsClosed result.2 := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact bundle_program_atom_sessions_closed setup checks representation created selected pairs publicKey challenge writer
    owner (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) held original originalSupported

/-- The real typed Bundle byte-result map preserves the same session invariant and full reached state. -/
theorem typed_bundle_atom_sessions_closed [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (owner : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : AtomSessionsClosed before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle owner)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle owner))).run before)) :
    AtomSessionsClosed result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
    cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact bundle_atom_sessions_closed cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge cfg.writer owner before.2 held actual actualSupported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_sessions_closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_atom_sessions_closed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_atom_sessions_closed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_atom_sessions_closed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_sessions_closed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_sessions_closed, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_sessions_closed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_sessions_closed]
