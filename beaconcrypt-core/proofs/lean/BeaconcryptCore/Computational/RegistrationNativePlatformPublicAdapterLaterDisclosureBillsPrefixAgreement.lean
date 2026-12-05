-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixContinuation
/-! The actual logged Beacon agreement uses supplied local scalars, pure root-family replies and zero-cost pool decapsulation. Its complete source AST pays no native uniform fee for any request reply or environment journal state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
private theorem zero_weight {J : Type} {oracle : OracleSpec J} (work : OracleComp oracle Value) :
    Weighted (fun _ => 0) work 0 := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [Weighted, isQueryBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun reply => ih reply⟩
private theorem beacon_request_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps qEncap)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) selected)) 0 := by
  rcases selected with ⟨query, word⟩
  cases query with
  | convertPublic value =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive]
    apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => 1) _ _ _ 0
    · apply RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl) _ 0
      simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero setup owner.prekeyScalar (.convertPublic value)
          ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩
    · intro coin
      simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        Weighted, isQueryBound_query_iff]
  | convertSecret value =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive]
    apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => 1) _ _ _ 0
    · apply RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl) _ 0
      simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero setup owner.prekeyScalar (.convertSecret value)
          ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩
    · intro coin
      simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        Weighted, isQueryBound_query_iff]
  | generate value =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive]
    apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => 1) _ _ _ 0
    · apply RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl) _ 0
      simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero setup owner.prekeyScalar (.generate value)
          ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩
    · intro coin
      simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        Weighted, isQueryBound_query_iff]
  | dh value =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive]
    apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => 1) _ _ _ 0
    · apply RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl) _ 0
      simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero setup owner.prekeyScalar (.dh value)
          ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩
    · intro coin
      simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        Weighted, isQueryBound_query_iff]
  | encapsulate key => trivial
  | root request =>
    simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      Weighted, isQueryBound_query_iff]
  | decapsulate ciphertext =>
    cases ciphertext <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
      Weighted, isQueryBound_query_iff]
private theorem logged_request_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps qEncap)
      ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime selected).run environment) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  exact RegistrationNativeWeightedContext.map_bound _ _ _ 0
    (beacon_request_fee qSign caps qEncap setup owner oneTime selected)
/-- The complete actual logged Beacon agreement pays no native uniform fee, including arbitrary source results and its persistent request journal. -/
theorem prefix_agreement_program_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps qEncap)
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment) 0 :=
  PqxdhRecordLiftCtxProgramBounds.weighted_run (fun _ => 0) _ _ _ 0 environment (zero_weight _)
    (logged_request_fee qSign caps qEncap setup owner oneTime)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_agreement_program_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_agreement_program_fee
