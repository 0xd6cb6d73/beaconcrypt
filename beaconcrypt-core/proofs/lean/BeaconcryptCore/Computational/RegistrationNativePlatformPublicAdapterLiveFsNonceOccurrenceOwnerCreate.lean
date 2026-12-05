-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerPool

/-! Actual Create associates the fresh provider ordinal with its returned stored owner. Full reached states are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Native work retains the complete provider and historical-read coordinate. -/
theorem native_provider_frame (work : StateT (Native n source P) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((nativeWork work).run before)) :
    result.2.1.2 = before.1.2 := by
  simp only [nativeWork, StateT.run, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  rfl

/-- The actual masked World query keeps the provider from the same full entered state. -/
theorem world_provider_frame (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries query).run before)) :
    result.2.1.2 = before.1.2 := by
  simp only [Component.World.maskedQueries, Component.finishNative, Component.World.queries,
    worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Every original coin subprogram in Create retains the complete provider coordinate. -/
theorem create_coins_provider_frame (work : ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (simulateQ (fun query => (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inl query))) work)).run before)) :
    result.2.1.2 = before.1.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    have frame := world_provider_frame (.inl query) before (reply, middle) queried
    exact (ih reply middle result continued).trans frame

/-- The original Create program appends its same fresh pool handle to the returned owner list. -/
theorem create_program_handles (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : OwnerHandles owners before.1.2.1.1.keys.length)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run before)) :
    OwnerHandles result.1.2 result.2.1.2.1.1.keys.length := by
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
  have bornFresh := component_create_fresh setup selected pairs publicKey challenge false afterPrekey (born, afterBorn) bornSupported
  obtain ⟨pair, bornHandle, _, bornKeys⟩ := bornFresh
  have oldHeld : OwnerHandles owners afterPrekey.1.2.1.1.keys.length := by
    rw [prekeyFrame, identityFrame]
    exact held
  have appended := owner_handles_append owners afterPrekey.1.2.1.1.keys.length oldHeld
    (RegistrationNativeBeaconBirth.owner setup source
      (RegistrationNativeBeaconCreateProgram.pin edPin mlPin keyId) identity prekey born worldOwner)
    (by simpa only [RegistrationNativeBeaconBirth.owner] using bornHandle)
  have worldKeys : afterWorld.1.2.1.1.keys = afterBorn.1.2.1.1.keys :=
    congrArg (fun current => current.1.1.keys) worldFrame
  rw [worldKeys, bornKeys, List.length_append, List.length_singleton]
  exact appended

/-- Actual Create commits the returned owner list over its same reached provider pool. -/
theorem create_handles (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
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
  exact create_program_handles setup checks representation created selected pairs publicKey challenge edPin mlPin keyId
    (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) held original originalSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.native_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.native_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_handles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_coins_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_create_fresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_append]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_handles]
