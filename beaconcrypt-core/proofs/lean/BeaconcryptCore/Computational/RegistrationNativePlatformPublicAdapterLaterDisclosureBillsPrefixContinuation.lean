-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixRecord
/-! Native post-agreement completion retains the actual first-record opening and all known-kernel installation/abort outcomes at one64-byte fee. No source success or caller callback certificate is assumed. -/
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
private theorem phase_zero (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    NativeFee (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) index phase) 0 := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, Weighted]
/-- Actual owner abort changes the source phase and pays no native uniform fee. -/
theorem prefix_abort_source_fee (owner : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (PrefixTrustedCost (n := n) (KemSK := KemSK))
      (((RegistrationNativeBeaconFrontend.abort owner).run owners).run environment) 0 := by
  exact native_bind _ _ 0 0 (native_effect _) (fun _ _ _ => by trivial) owners environment
/-- The actual installation uses a known completed kernel; success, refusal and the subsequent abort all have zero native sampling fee. -/
theorem prefix_install_source_fee (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : registration.CompletedBeacon) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (PrefixTrustedCost (n := n) (KemSK := KemSK))
      (((RegistrationNativePlatformBeaconFinish.install index owner completed).run owners).run environment) 0 := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  apply native_bind _ _ 0 0 (native_effect _) _ owners environment
  intro installed
  cases installed with
  | false =>
    exact native_bind _ _ 0 0 (prefix_abort_source_fee owner) (fun _ _ _ => by trivial)
  | true =>
    exact native_bind _ _ 0 0 (phase_zero _ _) (fun _ _ _ => by trivial)
/-- Every actual post-agreement outcome retains the original opening and known-kernel installation under the same64-byte native allowance. -/
theorem prefix_continuation_source_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (agreed : RustM agreement.AgreementEffect) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (PrefixTrustedCost (n := n) (KemSK := KemSK))
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner agreed).run owners).run environment) 64 := by
  have abortTail : ∀ reply : RustM (Option Pqxdh.Bytes), NativeFee (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (RegistrationNativeBeaconFrontend.abort owner *> pure reply) 64 := by
    intro reply
    simpa only [seqRight_eq_bind] using native_bind _ _ 0 64 (prefix_abort_source_fee owner) (fun _ _ _ => by trivial)
  cases agreed with
  | fail error => exact abortTail _ owners environment
  | div => exact abortTail _ owners environment
  | ok phase =>
    cases phase <;> first
      | exact abortTail _ owners environment
      | apply native_bind _ _ 64 0 (prefix_record_source_fee setup wire _) _ owners environment
    intro opened
    cases opened with
    | fail error | div =>
      simpa only [seqRight_eq_bind] using native_bind _ _ 0 0 (prefix_abort_source_fee owner) (fun _ _ _ => by trivial)
    | ok result =>
      cases result with
      | Err error =>
        simpa only [seqRight_eq_bind] using native_bind _ _ 0 0 (prefix_abort_source_fee owner) (fun _ _ _ => by trivial)
      | Ok established => exact prefix_install_source_fee index owner established
/-- The literal native Word post-agreement continuation preserves its64-byte original-record allowance for arbitrary agreement frames. -/
theorem prefix_continuation_fee {E : Type} (qSign : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (agreed : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps qEncap)
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word (n := n) (E := E)
        setup wire index owner agreed).run owners).run environment) 64 :=
  prefix_world_fee qSign caps qEncap _ _ 64 owners environment
    (prefix_continuation_source_fee setup wire index owner _ owners environment)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_abort_source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_abort_source_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_install_source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_install_source_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_continuation_source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_continuation_source_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_continuation_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_continuation_fee
