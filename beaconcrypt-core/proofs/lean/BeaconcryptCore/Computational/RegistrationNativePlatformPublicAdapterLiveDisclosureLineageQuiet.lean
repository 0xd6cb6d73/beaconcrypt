-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld
import BeaconcryptCore.Computational.RegistrationNativeBeaconPrefixSafe
import BeaconcryptCore.Computational.RegistrationNativePlatformTokenFrames
/-! Actual native administrative and private KEM callbacks preserve current established rooted kernels. The only excluded trusted capabilities assign a new established root; those use the separate actual Build/Finish birth and installation receipts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet
open BeaconcryptCore.Refinement
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld (PositionedWorld)
variable {n : Nat} {I KemSK P E A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
variable (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)

def Safe : (Trusted n KemSK).Domain → Prop
  | .inl (.inr request) => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.Quiet request
  | _ => True

/-- Every actual non-install trusted callback retains all current established stream origins, including private KEM changes and actual primitive cache effects. -/
theorem trusted (query : (Trusted n KemSK).Domain) (safe : Safe query)
    (before : Native) (result : (Trusted n KemSK).Range query × Native)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support ((RegistrationNativeExperiment.trusted setup checks representation created source query).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2.server.world.world.1 := by
  cases query with
  | inl query =>
    change result ∈ support ((RegistrationNativeExperiment.world (PqxdhRecordLiftWorld.effects query)).run before) at supported
    simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server, StateT.run,
      Functor.map_map, support_map] at supported
    obtain ⟨inner, called, rfl⟩ := supported
    cases query with
    | inl coin =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.effects setup serverOrigins beaconOrigins
        (.inl coin) trivial before.server.world.world.1 inner invariant called
    | inr request =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.effects setup serverOrigins beaconOrigins
        (.inr request) safe before.server.world.world.1 inner invariant called
  | inr query =>
    simp only [RegistrationNativeExperiment.trusted, StateT.run, mem_support_bind_iff] at supported
    obtain ⟨inner, called, returned⟩ := supported
    rw [mem_support_pure_iff] at returned
    cases returned
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.sampled setup serverOrigins beaconOrigins
      _ before.server.world.world.1 inner invariant called

/-- Arbitrary actual non-install trusted work preserves the entire installed stream family. -/
theorem program (work : OracleComp (Trusted n KemSK) A)
    (allowed : work.AllQueriesSatisfy (Safe (n := n) (KemSK := KemSK)))
    (before : Native) (result : A × Native)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source) work).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2.server.world.world.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact invariant
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact ih middle.1 (allowed.2 middle.1) middle.2 result
      (trusted setup checks representation created serverOrigins beaconOrigins query allowed.1 before middle invariant called) continued

def Work (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy (Safe (n := n) (KemSK := KemSK))

/-- Closing the actual source owner/environment stack preserves the same established World kernels under all permitted local bookkeeping. -/
theorem beacon (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (allowed : Work work) (before : Native) (result : A × Native)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created work).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2.server.world.world.1 := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, bind_pure_comp, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact program setup checks representation created serverOrigins beaconOrigins
    ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world))
    (allowed before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world)) before inner invariant called

private theorem old_safe (query : (Trusted n KemSK).Domain)
    (safe : RegistrationNativeWorldOwnerFrame.Safe query) : Safe query := by
  cases query with
  | inr query => trivial
  | inl query => cases query with
    | inl coin => trivial
    | inr request => cases request <;> trivial

private theorem old_work (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (safe : RegistrationNativeBeaconPrefixSafe.Work work) : Work work := by
  intro owners environment
  exact (safe owners environment).mono old_safe

private theorem pure_work (value : A) : Work (pure value : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A) :=
  fun _ _ => allQueriesSatisfy_pure _ _

private theorem bind_work (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (next : A → RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State B)
    (first : Work work) (later : ∀ value, Work (next value)) : Work (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun result => later result.1.1 result.1.2 result.2)

private theorem local_work (change : RegistrationNativeBeaconFrontend.State source →
    A × RegistrationNativeBeaconFrontend.State source) :
    Work (fun owners => pure (change owners) : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A) :=
  fun _ _ => allQueriesSatisfy_pure _ _

private theorem lift_work (work : OracleComp (Trusted n KemSK) A)
    (allowed : work.AllQueriesSatisfy (Safe (n := n) (KemSK := KemSK))) :
    Work (RegistrationNativeAgreementJournal.lift (source := source) (Auxiliary := RegistrationServerRoleBackend.State) work) := by
  intro owners environment
  rw [RegistrationNativeAgreementJournal.lift_run, ← bind_pure_comp]
  exact allQueriesSatisfy_bind allowed fun _ => allQueriesSatisfy_pure _ _

private theorem effect_work (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (safe : Safe (KemSK := KemSK) (.inl query)) :
    Work (RegistrationNativeBeaconFrontend.effect (KemSK := KemSK) (mldsaSource := source)
      (Auxiliary := RegistrationServerRoleBackend.State) query) :=
  lift_work _ ((allQueriesSatisfy_query_iff _ _).mpr safe)

private theorem prepare_work (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativeBeaconPrefixSafe.Work (RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.prepare
  apply RegistrationNativeBeaconPrefixSafe.bind_safe _ _ (RegistrationNativeBeaconPrefixSafe.sample_safe _)
  intro identity
  apply RegistrationNativeBeaconPrefixSafe.bind_safe _ _ (RegistrationNativeBeaconPrefixSafe.sample_safe _)
  intro prekey
  exact RegistrationNativeBeaconPrefixSafe.pure_safe _

/-- Original source creation reaches only genuine draws, indexed KEM creation and inactive-owner allocation; no established stream is assigned or replaced. -/
theorem create_work (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Work (RegistrationNativeBeaconFrontend.create (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) setup source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.create
  apply bind_work _ _ (old_work _ (prepare_work edPin mlPin keyId))
  intro prepared
  cases prepared with
  | fail error | div => exact pure_work _
  | ok optional => cases optional with
    | none => exact pure_work _
    | some prepared =>
      unfold RegistrationNativeBeaconFrontend.appendBorn
      apply bind_work _ _ (old_work _ (RegistrationNativeBeaconPrefixSafe.kem_safe _))
      intro born
      apply bind_work _ _ (effect_work (.inr (.appendOwner keyId edPin .fresh)) trivial)
      intro worldOwner
      apply bind_work _ _ (local_work fun owners => (owners, owners))
      intro owners
      apply bind_work _ _ (local_work fun _ => ((), owners ++ [_]))
      intro unused
      exact pure_work _

/-- Actual creation preserves all earlier established root-relative streams while appending its new inactive owner. -/
theorem create (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (result : RustM (Option Nat) × Native)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created
      (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId)).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2.server.world.world.1 :=
  beacon setup checks representation created serverOrigins beaconOrigins _ (create_work setup edPin mlPin keyId) before result invariant supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.trusted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.trusted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.create_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.create_work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.create
