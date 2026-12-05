-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost
/-! The complete actual Init source AST includes the fresh scalar, publication and terminal owner update. Its native fee is derived through both mutable state layers and every source failure branch. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost (cost)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Spec" => RegistrationNativePlatformGenericBundle.Spec E n KemSK
local notation "M" => RegistrationNativePlatformGenericBundle.M source Auxiliary (OracleComp Spec)
attribute [local irreducible] RegistrationNativePlatformBeaconPublication.begin RegistrationNativeBeaconFrontend.outgoing
private def Bounded (packetCap : Nat) (work : M Value) (cap : Nat) : Prop :=
  ∀ owners environment, Weighted (cost packetCap) ((work.run owners).run environment) cap
private theorem sample_fee (packetCap : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (cost (n := n) (E := E) (KemSK := KemSK) packetCap)
      (((RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar)).run owners).run environment) 32 := by
  change Weighted (cost packetCap)
    (simulateQ RegistrationNativePlatformGenericBundle.trustedLift
      (((RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar).run owners).run environment)) 32
  have weighted := RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl)
    PqxdhJointGapDh.sampleScalar 32 PqxdhJointGapDh.sampleScalar_uniform
  have interpreted := RegistrationNativeWeightedContext.run_bound (fun _ => 1)
    (fun query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain =>
      cost (n := n) (E := E) (KemSK := KemSK) packetCap (.inl query))
    (fun query => RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (mldsaSource := source)
      (Auxiliary := Auxiliary) (.inl query))
    PqxdhJointGapDh.sampleScalar 32 owners environment (by simpa only [Nat.one_mul] using weighted)
    (fun query first second => by
      simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, StateT.run_map,
        cost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        Weighted, isQueryBound_query_iff])
  simp only [RegistrationNativeBeaconFrontend.sample]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (spec := RegistrationNativeBeaconFrontend.Trusted n KemSK)
    (fun query => cost (n := n) (E := E) (KemSK := KemSK) packetCap (.inl query)) _ _ _ 32 interpreted
  intro query
  simp [RegistrationNativePlatformGenericBundle.trustedLift, Weighted, isQueryBound_query_iff]

private theorem terminal_fee (packetCap : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (index : Nat) (finished : registration.PublishedBeaconInit (alloc.vec.Vec U8))
    (oneTime : PqxdhJointGapDh.ScalarBytes) :
    Bounded (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) packetCap
      (do
        RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
        let _ ← RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
        pure (RustM.ok (some finished.encoded) : RustM (Option (alloc.vec.Vec U8)))) 0 := by
  intro owners environment
  dsimp [RegistrationNativePlatformGenericBundle.liftLegacy, RegistrationNativeBeaconFrontend.updatePhase,
    RegistrationNativeBeaconFrontend.effect, StateT.run]
  simp [RegistrationNativePlatformGenericBundle.trustedLift, cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
    Weighted]
/-- Every actual generic Init publication, including an absent or inactive owner and every failing writer prefix, has a source-derived native fee. -/
theorem prefix_bundle_program_fee (packetCap : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (cost (n := n) (E := E) (KemSK := KemSK) packetCap)
      (((RegistrationNativePlatformGenericBundle.program E setup source index).run owners).run environment)
      (96 + 2 * packetCap) := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · trivial
  · rename_i owner found
    split
    · trivial
    · rename_i supplied selected
      cases supplied with
      | some oneTime =>
        simp only [StateT.run_bind]
        rw [show 96 + 2 * packetCap = (64 + 2 * packetCap) + 32 by omega]
        apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ (64 + 2 * packetCap) 32
        · exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee
            packetCap setup index owner oneTime owners environment
        · intro published
          rcases published with ⟨⟨result, afterOwners⟩, afterEnvironment⟩
          cases result with
          | fail error | div => trivial
          | ok result =>
            cases result with
            | Err error => trivial
            | Ok finished =>
              exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ 0 _
                (terminal_fee (n := n) (E := E) packetCap owner index finished oneTime afterOwners afterEnvironment) (by omega)
      | none =>
        simp only [StateT.run_bind]
        rw [show 96 + 2 * packetCap = 32 + (64 + 2 * packetCap) by omega]
        apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 32 (64 + 2 * packetCap)
        · exact sample_fee packetCap owners environment
        · intro sampled
          rcases sampled with ⟨⟨oneTime, current⟩, reached⟩
          rw [← Nat.add_zero (64 + 2 * packetCap)]
          apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ (64 + 2 * packetCap) 0
          · exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee
              packetCap setup index owner oneTime current reached
          · intro published
            rcases published with ⟨⟨result, afterOwners⟩, afterEnvironment⟩
            cases result with
            | fail error | div => trivial
            | ok result =>
              cases result with
              | Err error => trivial
              | Ok finished =>
                exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ 0 _
                  (terminal_fee (n := n) (E := E) packetCap owner index finished oneTime afterOwners afterEnvironment) (by omega)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_bundle_program_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_bundle_program_fee
