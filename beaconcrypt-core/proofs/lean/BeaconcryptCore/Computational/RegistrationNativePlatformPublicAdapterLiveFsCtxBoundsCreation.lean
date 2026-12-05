-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsAuxiliary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCreateMarkers

/-! The literal Create program samples the original identity/prekey, creates its KEM handle and appends its actual owner once. Its classical/provider work and fresh reached Word commit are retained. Only a literal World hash could consume a CTX class, and the actual Create program makes no such request. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Only a literal World hash in the trusted constructor language consumes a CTX hash request. -/
def creationHash : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain → Prop
  | .inl query => worldHash query
  | .inr _ => False

instance creationHashDecidable : DecidablePred (creationHash (n := n) (KemSK := KemSK)) := fun query => by
  cases query <;> dsimp only [creationHash] <;> infer_instance

/-- Original stateful classical callbacks retain their actual probability work and auxiliary poststate at zero CTX cost. -/
theorem classical_aux_class (kind : QueryClass) (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) :
    ((Component.ServerAccept.auxiliary work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  unfold Component.ServerAccept.auxiliary
  apply finish_native_class_bound
  simpa only [nativeWork, StateT.run, isQueryBoundP_map_iff] using
    coins_service_bound kind (work.run before.1.1.server.world.auxiliary)

/-- Every original classical serverOther callback is the same zero-CTX auxiliary computation on its supplied seed and converted identity. -/
theorem classical_primitive_class (kind : QueryClass)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : State n source P KemSK) :
    ((Component.ServerAccept.primitive setup checks representation seed query).run before).IsQueryBoundP (servicePredicate kind) 0 :=
  classical_aux_class kind _ before

section Configured
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- All actual trusted constructor callbacks supply their own complete-state class bound, including the original literal secret-valued fallbacks. -/
theorem constructor_query_class (kind : QueryClass)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (before : State n source P KemSK) :
    ((Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge query).run before).IsQueryBoundP
      (servicePredicate kind) (if (creationHash (n := n) (KemSK := KemSK)) query then (match kind with | .hash => 1 | _ => 0) else 0) := by
  rcases query with query | (query | (query | query))
  · exact world_class_bound kind query before
  · simpa only [creationHash, ite_false, Component.BeaconCreate.trusted] using
      classical_primitive_class kind setup checks representation created.seed query before
  · cases query with
    | create =>
      simp only [creationHash, ite_false, Component.BeaconCreate.trusted]
      convert routed_kem_class kind setup selected pairs publicKey challenge false (.inr (.inl .create)) before using 1; rfl
    | reveal handle =>
      simp only [creationHash, ite_false, Component.BeaconCreate.trusted]
      convert read_kem_class kind setup selected pairs publicKey challenge handle before using 1; rfl
    | decapsulate handle ciphertext => exact isQueryBoundP_pure (servicePredicate kind) _ _
  · exact isQueryBoundP_pure (servicePredicate kind) _ _

/-- Arbitrary trusted constructor syntax composes only its literal World-hash count; actual callback facts are supplied internally. -/
theorem creation_adaptive_class (kind : QueryClass)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A) (count : Nat)
    (bounded : work.IsQueryBoundP (creationHash (n := n) (KemSK := KemSK)) count) (before : State n source P KemSK) :
    ((simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge) work).run before).IsQueryBoundP
      (servicePredicate kind) (count * (match kind with | .hash => 1 | _ => 0)) :=
  state_class_bound (creationHash (n := n) (KemSK := KemSK)) (servicePredicate kind)
    (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge) work count _ bounded
    (constructor_query_class setup checks representation created selected pairs publicKey challenge kind) before
end Configured

private theorem create_coins_no_hash {X : Type} (work : ProbComp X) :
    OracleComp.IsQueryBoundP (spec := RegistrationNativeBeaconFrontend.Trusted n KemSK)
      (simulateQ (fun query => ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inl query)) : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) _)) work)
      (creationHash (n := n) (KemSK := KemSK)) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) (creationHash (n := n) (KemSK := KemSK)) work 0 (isQueryBoundP_false work 0)
  intro query
  simp [isQueryBoundP_query_iff, creationHash, worldHash]

/-- The actual constructor's two original samplers, KEM creation and owner append contain no World hash, for every owner roster and pin. -/
theorem creation_program_source_class (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    (Component.BeaconCreate.program (n := n) setup edPin mlPin keyId owners).IsQueryBoundP (creationHash (n := n) (KemSK := KemSK)) 0 := by
  simp only [Component.BeaconCreate.program]
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · convert create_coins_no_hash (n := n) (KemSK := KemSK) PqxdhJointIdentity.sampleSeed using 1; rfl
  intro identity _supported
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · convert create_coins_no_hash (n := n) (KemSK := KemSK) PqxdhJointGapDh.sampleScalar using 1; rfl
  intro prekey _supported
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · rw [isQueryBoundP_query_iff]; intro counted; change False at counted; contradiction
  intro born _supported
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · rw [isQueryBoundP_query_iff]; intro counted; change False at counted; contradiction
  intro worldOwner _supported
  exact isQueryBoundP_pure (creationHash (n := n) (KemSK := KemSK)) _ 0

/-- Every actual interpreted constructor program is zero in all three CTX classes, without caller source, syntax or primitive assumptions. -/
theorem creation_program_class (kind : QueryClass)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK) :
    ((simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [Nat.zero_mul] using
    creation_adaptive_class setup checks representation created selected pairs publicKey challenge kind _ 0
      (creation_program_source_class (n := n) (KemSK := KemSK) setup edPin mlPin keyId owners) before

/-- Original owner/Env wrappers commit over the actual complete reached Word; their Get/Put masks add no query. This is local all-state composition. -/
theorem beacon_body_class (kind : QueryClass)
    (work : StateT (RegistrationNativeBeaconFrontend.State source) (StateT Env (ServiceM n source P KemSK)) A)
    (count : Nat)
    (bounded : ∀ owners environment before, (((work.run owners).run environment).run before).IsQueryBoundP (servicePredicate kind) count)
    (before : State n source P KemSK) :
    ((beaconWork work).run before).IsQueryBoundP (servicePredicate kind) count := by
  rw [beacon_work_run]
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using bounded _ _ _

private theorem creation_state_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

attribute [local irreducible] Component.BeaconCreate.trusted Component.BeaconCreate.program

/-- Actual public Create retains original coin draws, provider changes and owner publication over the freshly reached Word at zero CTX cost. -/
theorem creation_class (kind : QueryClass)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (before : State n source P KemSK) :
    ((Component.BeaconCreate.create (n := n) (source := source) (P := P) (KemSK := KemSK) setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  change ((beaconWork (fun owners environment =>
    (fun actual => (actual, environment)) <$>
      simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
        (Component.BeaconCreate.program setup edPin mlPin keyId owners))).run before).IsQueryBoundP (servicePredicate kind) 0
  apply beacon_body_class
  intro owners environment current
  simpa only [creation_state_map_apply, StateT.run, isQueryBoundP_map_iff] using
    creation_program_class kind setup checks representation created selected pairs publicKey challenge edPin mlPin keyId owners current

/-- Public Create submits no selected encryption plaintext, for any chosen maximum. -/
theorem creation_fits (maximum : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (before : State n source P KemSK) :
    ((Component.BeaconCreate.create (n := n) (source := source) (P := P) (KemSK := KemSK) setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) :=
  no_seals_plaintext_fits _ maximum
    (creation_class .seal setup checks representation created selected pairs publicKey challenge edPin mlPin keyId before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creationHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creationHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creationHashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creationHashDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_aux_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_aux_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_primitive_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_primitive_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.constructor_query_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.constructor_query_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_adaptive_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_adaptive_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_program_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_program_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_body_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_body_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_aux_class includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_service_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.constructor_query_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.routed_kem_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_primitive_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_body_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class]
