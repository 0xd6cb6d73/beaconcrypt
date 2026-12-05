-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
/-! The stronger live-disclosure control uses actual source Create with original seed/scalar sampling and native/World effects. No source success or positive freshness is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard
variable (hmac : HmacSha512)



variable {n : Nat} {Auxiliary : Type}
open RegistrationNativeBeaconFrontend (M)

def coin : QueryImpl unifSpec (OracleComp (RegistrationNativeBeaconFrontend.Trusted n Unit)) :=
  fun query => (RegistrationNativeBeaconFrontend.Trusted n Unit).query (.inl (.inl query))

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Source probability work keeps the local owner list and environment unchanged while retaining each original uniform query. -/
theorem sample_run {A : Type} (draw : ProbComp A) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.sample draw : M n Unit source Auxiliary A).run owners).run env) =
      (fun value => ((value, owners), env)) <$> simulateQ coin draw := by
  have routed : (fun query => (RegistrationNativeBeaconFrontend.effect (.inl query) : M n Unit source Auxiliary _)) =
      ((coin (n := n)).liftTarget (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
        (OracleComp (RegistrationNativeBeaconFrontend.Trusted n Unit)))).liftTarget (M n Unit source Auxiliary) := rfl
  unfold RegistrationNativeBeaconFrontend.sample
  rw [routed, simulateQ_liftTarget, simulateQ_liftTarget]
  change (((StateT.lift (StateT.lift (simulateQ coin draw)) : M n Unit source Auxiliary A).run owners).run env) = _
  simp only [StateT.run, lift_apply, map_apply, Functor.map_map]
  rfl

private theorem run_bind {A B : Type} (work : M n Unit source Auxiliary A) (next : A → M n Unit source Auxiliary B)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((work >>= next).run owners).run env) = (do
      let result ← (work.run owners).run env
      ((next result.1.1).run result.1.2).run result.2) := rfl

private theorem run_pure {A : Type} (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((pure value : M n Unit source Auxiliary A).run owners).run env) = pure ((value, owners), env) := rfl

private theorem effect_run (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.effect query : M n Unit source Auxiliary _).run owners).run env) =
      (fun reply => ((reply, owners), env)) <$> (RegistrationNativeBeaconFrontend.Trusted n Unit).query (.inl query) := by
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run, lift_apply, map_apply, Functor.map_map]
  rfl

/-- The actual constructor retains the Server pin and both original uniform draws. -/
theorem prepare (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := Unit) (Auxiliary := Auxiliary) source edPin mlPin keyId = (do
      let identity ← RegistrationNativeBeaconFrontend.sample PqxdhJointIdentity.sampleSeed
      let prekey ← RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar
      pure (.ok (some (⟨⟨⟨edPin, keyId⟩, mlPin⟩, identity, prekey⟩ : RegistrationNativeBeaconFrontend.Prepared source)))) := by
  rfl

/-- The source constructor makes both original draws before the actual indexed KEM and owner-allocation suffix. -/
theorem create (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativeBeaconFrontend.create (n := n) (Auxiliary := Auxiliary) (setup hmac) source edPin mlPin keyId = (do
      let identity ← RegistrationNativeBeaconFrontend.sample PqxdhJointIdentity.sampleSeed
      let prekey ← RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar
      RegistrationNativeBeaconFrontend.appendBorn (setup hmac) source edPin keyId ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey) := by
  unfold RegistrationNativeBeaconFrontend.create
  rw [prepare]
  simp only [bind_assoc, pure_bind]

/-- The exact prepared trace contains both original draws with no invented Beacon credential or pin hash. -/
theorem prepare_run (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := Unit) source edPin mlPin keyId).run owners).run env) = (do
      let identity ← simulateQ coin PqxdhJointIdentity.sampleSeed
      let prekey ← simulateQ coin PqxdhJointGapDh.sampleScalar
      pure ((.ok (some (⟨⟨⟨edPin, keyId⟩, mlPin⟩, identity, prekey⟩ : RegistrationNativeBeaconFrontend.Prepared source)), owners), env)) := by
  rw [prepare]
  simp only [run_bind, sample_run, run_pure, bind_map_left]

/-- Every constructor reply carries the actual two draws and reached KEM and owner-allocation results. -/
theorem create_run (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.create (n := n) (setup hmac) source edPin mlPin keyId).run owners).run env) = (do
      let identity ← simulateQ coin PqxdhJointIdentity.sampleSeed
      let prekey ← simulateQ coin PqxdhJointGapDh.sampleScalar
      let born ← (RegistrationNativeBeaconFrontend.Trusted n Unit).query (.inr (.inr (.inl .create)))
      let worldOwner ← (RegistrationNativeBeaconFrontend.Trusted n Unit).query (.inl (.inr (.appendOwner keyId edPin .fresh)))
      pure ((.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner (setup hmac) source
        ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner]), env)) := by
  rw [RegistrationNativeBeaconBirth.create_program, prepare_run]
  simp only [bind_assoc, pure_bind]
  congr 1

/-- In particular, no primitive result or random draw can turn this concrete source constructor into a refusal or Rust failure. -/
theorem create_success (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (supported : result ∈ support (((RegistrationNativeBeaconFrontend.create (n := n) (setup hmac) source edPin mlPin keyId).run owners).run env)) :
    result.1.1 = .ok (some owners.length) := by
  rw [create_run] at supported
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨identity, _, prekey, _, born, _, worldOwner, _, returned⟩ := supported
  exact congrArg (fun value => value.1.1) returned

/-- Interpreting the actual primitive callbacks cannot introduce a source failure into this constructor. -/
theorem interpreted_success {Private : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n Unit) (StateT Private ProbComp))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : Private) (result : ((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary) × Private)
    (supported : result ∈ support ((simulateQ implementation
      (((RegistrationNativeBeaconFrontend.create (setup hmac) source edPin mlPin keyId).run owners).run env)).run before)) :
    result.1.1.1 = .ok (some owners.length) := by
  apply create_success hmac edPin mlPin keyId owners env result.1
  apply OracleComp.support_simulateQ_run'_subset implementation _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

/-- The literal native wrapper returns the fresh public owner handle on every supported execution of this concrete control. -/
theorem native_success (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativeExperiment.State n Unit source)
    (result : RustM (Option Nat) × RegistrationNativeExperiment.State n Unit source)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon (setup hmac) checks (representation hmac)
      created (RegistrationNativeBeaconFrontend.create (setup hmac) source edPin mlPin keyId)).run before)) :
    result.1 = .ok (some before.beacons.length) := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨⟨⟨reply, ownersAfter⟩, environmentAfter⟩, rawAfter⟩, called, returned⟩ := supported
  have success := interpreted_success hmac
    (RegistrationNativeExperiment.trusted (setup hmac) checks (representation hmac) created source)
    edPin mlPin keyId before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world)
    before (((reply, ownersAfter), environmentAfter), rawAfter) called
  exact (congrArg Prod.fst returned).trans success

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.sample_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.sample_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.prepare
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.prepare_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.prepare_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.interpreted_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.interpreted_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.native_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.native_success
