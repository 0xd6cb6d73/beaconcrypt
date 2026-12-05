-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixWorld
/-! The actual native Beacon first-record dictionary charges exactly its shared hashes. All selected HKDF, detached AEAD and functional writer results are pure source computations; the complete opening controller therefore has a64-byte native fee. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private def NativeFee (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (cap : Nat) : Prop :=
  ∀ owners environment, Weighted PrefixTrustedCost ((work.run owners).run environment) cap
private theorem native_bind (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (next : Value → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Next)
    (firstCap nextCap : Nat) (firstBound : NativeFee work firstCap)
    (nextBound : ∀ value, NativeFee (next value) nextCap) : NativeFee (work >>= next) (firstCap + nextCap) := by
  intro owners environment
  simp only [StateT.run_bind]
  exact PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ _ _ (firstBound owners environment)
    (fun reached => nextBound reached.1.1 reached.1.2 reached.2)
private theorem native_effect (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    NativeFee (RegistrationNativeBeaconFrontend.effect (KemSK := KemSK) (Auxiliary := Auxiliary) (mldsaSource := source) query)
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, StateT.run_map,
    PrefixTrustedCost, Weighted, isQueryBound_query_iff]
private theorem native_update (update : RegistrationWorldAgreementCompiler.EnvState Auxiliary → RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    NativeFee (RegistrationNativeBeaconFrontend.updateEnv (n := n) (KemSK := KemSK) (mldsaSource := source) update) 0 := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.updateEnv, StateT.run_lift, Weighted]
private theorem native_sample (work : ProbComp Value) (cap : Nat) (bounded : work.IsTotalQueryBound cap) :
    NativeFee (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) (mldsaSource := source) work) cap := by
  intro owners environment
  have interpreted := RegistrationNativeWeightedContext.run_bound (fun _ => 1) PrefixTrustedCost
    (fun query => RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (mldsaSource := source)
      (Auxiliary := Auxiliary) (.inl query)) work cap owners environment
    (by simpa only [Nat.one_mul] using (RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1
      (fun _ => rfl) work cap bounded))
    (fun query current reached => native_effect (.inl query) current reached)
  simpa only [RegistrationNativeBeaconFrontend.sample] using interpreted
private theorem record_no_draws (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : RegistrationRecordPrimitives.Request)
    (nonhash : ¬ RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash query)
    (state : RawCtxSharedPrimitive.SharedState Unit) :
    ((RegistrationRecordPrimitives.implementation fixed writer query).run state).IsTotalQueryBound 0 := by
  cases query with
  | hash transcript | adHash request => simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash] at nonhash
  | write selected => cases selected <;> trivial
  | rootKdf request | initialKdf request | ratchetKdf request | «seal» request | openAead request => trivial
private theorem native_record (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Request) :
    NativeFee (RegistrationNativeBeaconFrontend.record (n := n) (Auxiliary := Auxiliary) (mldsaSource := source) setup wire query)
      (if RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash query then 64 else 0) := by
  unfold RegistrationNativeBeaconFrontend.record
  rw [← Nat.zero_add (if RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash query then 64 else 0)]
  apply native_bind _ _ 0 _ (native_update _)
  intro _
  cases query with
  | hash transcript =>
    change NativeFee (do
      let digest ← RegistrationNativeBeaconFrontend.hash (.Single (Std.Array.to_slice transcript.bytes))
      pure (core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest))) 64
    exact native_bind _ _ 64 0 (native_effect _) (fun _ _ _ => by trivial)
  | adHash request =>
    change NativeFee (do
      let digest ← RegistrationNativeBeaconFrontend.hash request
      pure (core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest))) 64
    exact native_bind _ _ 64 0 (native_effect _) (fun _ _ _ => by trivial)
  | rootKdf request =>
    apply native_sample _ 0
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      (record_no_draws setup.source wire.frameWrite (.rootKdf request) (by simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash]) ((), ∅))
  | initialKdf request =>
    apply native_sample _ 0
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      (record_no_draws setup.source wire.frameWrite (.initialKdf request) (by simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash]) ((), ∅))
  | ratchetKdf request =>
    apply native_sample _ 0
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      (record_no_draws setup.source wire.frameWrite (.ratchetKdf request) (by simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash]) ((), ∅))
  | «seal» request =>
    apply native_sample _ 0
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      (record_no_draws setup.source wire.frameWrite (.«seal» request) (by simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash]) ((), ∅))
  | write request =>
    apply native_sample _ 0
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      (record_no_draws setup.source wire.frameWrite (.write request) (by simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash]) ((), ∅))
  | openAead request =>
    apply native_sample _ 0
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      (record_no_draws setup.source wire.frameWrite (.openAead request) (by simp [RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash]) ((), ∅))
/-- The actual complete first-record opening controller has one native shared-hash fee, including all KDF replies and every failing continuation. -/
theorem prefix_record_source_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (completed : agreement.BeaconAgreement)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted PrefixTrustedCost
      (((simulateQ (RegistrationNativeBeaconFrontend.record (n := n) (Auxiliary := Auxiliary) (mldsaSource := source) setup wire)
        (RegistrationBeaconRecordExecutor.begin completed)).run owners).run environment) 64 := by
  exact RegistrationNativeWeightedContext.run_bound
    (fun query => if RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash query then 64 else 0)
    PrefixTrustedCost (RegistrationNativeBeaconFrontend.record setup wire) _ 64 owners environment
    (PqxdhRecordLiftCtxProgramBounds.weighted_indicator
      RegistrationNativePlatformIdentityFinishPrimitiveHashBounds.IsRecordHash 64 _ 1
      (RegistrationNativePlatformIdentityFinishControllerHashBounds.record_begin completed))
    (fun query current reached => native_record setup wire query current reached)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_record_source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_record_source_fee
