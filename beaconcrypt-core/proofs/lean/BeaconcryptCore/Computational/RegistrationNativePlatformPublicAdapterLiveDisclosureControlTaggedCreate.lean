-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative
/-! The entire actual source Create callback is unchanged by the additive KEM tag. Its no-encapsulation/no-decapsulation prefix property is derived from the literal constructor, then interpreted through the original source coins and complete native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative (Safe)
variable {n : Nat} {A B I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base Unit)
local notation "Trusted" => RegistrationNativeBeaconFrontend.Trusted n Unit
def Work (work : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A) : Prop :=
  ∀ owners env, ((work.run owners).run env).AllQueriesSatisfy (Safe (n := n))
private theorem pure_work (value : A) : Work (pure value : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A) :=
  fun _ _ => allQueriesSatisfy_pure _ _

private theorem bind_work (work : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A)
    (next : A → RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State B)
    (first : Work work) (later : ∀ value, Work (next value)) : Work (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun result => later result.1.1 result.1.2 result.2)

private theorem local_work (change : RegistrationNativeBeaconFrontend.State source →
    A × RegistrationNativeBeaconFrontend.State source) :
    Work (fun owners => pure (change owners) : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A) :=
  fun _ _ => allQueriesSatisfy_pure _ _

private theorem lift_work (work : OracleComp Trusted A)
    (allowed : work.AllQueriesSatisfy (Safe (n := n))) :
    Work (RegistrationNativeAgreementJournal.lift (source := source) (Auxiliary := RegistrationServerRoleBackend.State) work) := by
  intro owners environment
  rw [RegistrationNativeAgreementJournal.lift_run, ← bind_pure_comp]
  exact allQueriesSatisfy_bind allowed fun _ => allQueriesSatisfy_pure _ _

theorem effect_work (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (safe : Safe (.inl query)) :
    Work (RegistrationNativeBeaconFrontend.effect (KemSK := Unit) (mldsaSource := source)
      (Auxiliary := RegistrationServerRoleBackend.State) query) :=
  lift_work _ ((allQueriesSatisfy_query_iff _ _).mpr safe)


private theorem simulate_work {J : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State))
    (leaves : ∀ q, Work (impl q)) (work : OracleComp spec A) : Work (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_work _
  | query_bind q next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_work _ _ (leaves q) ih
theorem sample_work (work : ProbComp A) :
    Work (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := Unit) (mldsaSource := source)
      (Auxiliary := RegistrationServerRoleBackend.State) work) := by
  unfold RegistrationNativeBeaconFrontend.sample
  exact simulate_work _ (fun q => effect_work (.inl q) trivial) work
private theorem kem_work : Work (RegistrationNativeBeaconFrontend.kem (n := n) (KemSK := Unit)
    (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State) (.inr (.inl .create))) :=
  lift_work _ ((allQueriesSatisfy_query_iff _ _).mpr trivial)
private theorem prepare_work (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Work (RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := Unit)
      (Auxiliary := RegistrationServerRoleBackend.State) source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.prepare
  split <;> try exact pure_work _
  apply bind_work _ _ (sample_work _)
  intro identity
  apply bind_work _ _ (sample_work _)
  intro prekey
  exact pure_work _

/-- Original source creation reaches only genuine draws, key generation and inactive-owner allocation; no established stream is assigned or replaced. -/
theorem create_work (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Work (RegistrationNativeBeaconFrontend.create (n := n) (KemSK := Unit)
      (Auxiliary := RegistrationServerRoleBackend.State) setup source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.create
  apply bind_work _ _ (prepare_work edPin mlPin keyId)
  intro prepared
  cases prepared with
  | fail error | div => exact pure_work _
  | ok optional => cases optional with
    | none => exact pure_work _
    | some prepared =>
      unfold RegistrationNativeBeaconFrontend.appendBorn
      apply bind_work _ _ kem_work
      intro born
      apply bind_work _ _ (effect_work (.inr (.appendOwner keyId edPin .fresh)) trivial)
      intro worldOwner
      apply bind_work _ _ (local_work fun owners => (owners, owners))
      intro owners
      apply bind_work _ _ (local_work fun _ => ((), owners ++ [_]))
      intro unused
      exact pure_work _


/-- Same actual original trusted interpretation, including the complete generated private KEM pool and native poststate. -/
theorem native_create (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativeExperiment.beacon (n := n)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac)
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created
      (RegistrationNativeBeaconFrontend.create
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) source edPin mlPin keyId) =
    RegistrationNativeExperiment.beacon
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac)
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac) created
      (RegistrationNativeBeaconFrontend.create
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source edPin mlPin keyId) := by
  funext before
  unfold RegistrationNativeExperiment.beacon
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.create_program]
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.program sharedTag hmac created _
    (create_work (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) edPin mlPin keyId
      before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world))]

/-- The literal configured typed callback retains exactly the original source tree, without any whole-run premise. -/
theorem typed_create (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation (n := n) sharedTag hmac created owned
      (.inr (.create edPin mlPin keyId)) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.implementation hmac created owned
      (.inr (.create edPin mlPin keyId)) := by
  change RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativeExperiment.beacon _ _ _ _ _) =
    RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativeExperiment.beacon _ _ _ _ _)
  rw [native_create]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.sample_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.sample_work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.effect_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.effect_work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.create_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.create_work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.native_create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.native_create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.typed_create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.typed_create
