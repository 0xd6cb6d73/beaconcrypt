-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeBundleCosts
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Current native Bundle source fees preserve Ed signing and the real hash callbacks without charging removed Beacon ML signing randomness. Full owner/environment sequencing and all failed source replies remain actual. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle
open PqxdhRecordLiftInterface (EffectKind)
open RegistrationNativePrimitiveCosts (coinCost)
open RegistrationNativePublicationCosts (hashCost)
open RegistrationNativeCreateCosts (administrativeCost)
open RegistrationNativeTrustedCosts (bill sample_bound effect_bound)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind weighted_mono weighted_indicator)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}
/-- Current Bundle ledger: at most32 one-time bytes, four callback slots charged at the maximum hash fee and one owner-phase capability. -/
def bundleBill (kind : EffectKind) := coinCost 32 kind + (hashCost kind * 4 + administrativeCost kind)
/-- Actual outgoing Init callbacks have no Beacon ML signer fee or premise. -/
theorem outgoing_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (qKem : Nat) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (kind : EffectKind) :
    Weighted (bill (n := n) qKem kind)
      (((RegistrationNativeBeaconFrontend.outgoing setup source index owner query).run owners).run env)
      (hashCost kind) := by
  classical
  cases query with
  | inl query =>
    cases query with
    | hash request =>
      cases kind <;> exact effect_bound source qKem _ (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) owners env
    | sign request payload digest =>
      simp only [RegistrationNativeBeaconFrontend.outgoing, StateT.run_pure]
      trivial
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · simp only [RegistrationNativeBeaconFrontend.logEd, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      trivial
    · trivial
/-- The complete actual four-slot Init executor preserves the exact outgoing source fee in both mutable coordinates. -/
theorem program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (qKem : Nat) (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (kind : EffectKind) :
    Weighted (bill (n := n) qKem kind)
      (((simulateQ (RegistrationNativeBeaconFrontend.outgoing setup source index owner)
        (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
          ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)).run owners).run env)
      (hashCost kind * 4) := by
  apply RegistrationNativeWeightedContext.run_bound (fun _ => hashCost kind) _ _ _ _ owners env
  · simpa only [ite_true] using weighted_indicator (fun _ => True) (hashCost kind) _ 4
      ((isQueryBoundP_true_iff _ _).mpr (RegistrationNativeInitCosts.begin_bound _ _ _ _ _))
  · exact fun query current environment => outgoing_bound setup source qKem index owner query current environment kind

private noncomputable def suffix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) := do
  let published ← simulateQ (RegistrationNativeBeaconFrontend.outgoing setup source index owner)
    (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
      RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime)
      let _ ← RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent))
      pure (.ok (some finished.encoded))

private theorem suffix_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (qKem : Nat) (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (kind : EffectKind) :
    Weighted (bill (n := n) qKem kind) (((suffix setup source wire index owner oneTime).run owners).run env)
      (hashCost kind * 4 + administrativeCost kind) := by
  simp only [suffix, StateT.run_bind]
  apply weighted_bind _ _ _ _ _ (program_bound setup source qKem wire index owner oneTime owners env kind)
  rintro ⟨⟨published, after⟩, afterEnvironment⟩
  cases published with
  | fail error | div => trivial
  | ok result =>
    cases result with
    | Err previous => trivial
    | Ok finished =>
      simp only [StateT.run_bind, RegistrationNativeBeaconFrontend.updatePhase,
        StateT.run_modify, pure_bind]
      rw [← Nat.add_zero (administrativeCost kind)]
      apply weighted_bind _ _ _ _ _ (by
        cases kind <;> exact effect_bound source qKem _ (.inr (.advanceOwner owner.worldOwner .initSent)) _ _)
      exact fun _ => by trivial

/-- The complete current Bundle source pays only its possible one-time scalar and actual hash/owner callbacks. -/
theorem bundle_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (qKem : Nat) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (kind : EffectKind) :
    Weighted (bill (n := n) qKem kind) (((RegistrationNativeBeaconFrontend.bundle setup source wire index).run owners).run env)
      (bundleBill kind) := by
  simp only [RegistrationNativeBeaconFrontend.bundle, StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => simp only [StateT.run_pure]; trivial
  | some owner =>
    simp only []
    cases phase : owner.phase with
    | fresh =>
      change Weighted (bill qKem kind) (do
        let sampled ← ((RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar).run owners).run env
        ((suffix setup source wire index owner sampled.1.1).run sampled.1.2).run sampled.2) (bundleBill kind)
      apply weighted_bind _ _ _ _ _ (sample_bound source qKem kind _ 32 PqxdhJointGapDh.sampleScalar_uniform owners env)
      exact fun sampled => suffix_bound setup source qKem wire index owner sampled.1.1 sampled.1.2 sampled.2 kind
    | freshWithCoins oneTime =>
      convert weighted_mono _ _ _ (bundleBill kind) (suffix_bound setup source qKem wire index owner oneTime owners env kind) (by unfold bundleBill; omega) using 1
      simp only [suffix, StateT.run_bind]
      congr 1
    | initSent pending oneTime | established completed | aborted aborted =>
      all_goals simp only [StateT.run_pure]; trivial

/-- The actual public native Bundle compiler inherits this source bill without a removed Beacon signer premise. -/
theorem frontend_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (qSign qKem : Nat)
    (index : Nat) (before : RegistrationNativePublicFrontend.State source) (kind : EffectKind) :
    Weighted (fun query => RegistrationNativeRestrictedCosts.bill qSign qKem query kind)
      ((RegistrationNativePublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        (.inr (.bundle index))).run before) (bundleBill kind) := by
  have actual := RegistrationNativeTrustedCosts.embedded_program qSign qKem kind _ _
    (bundle_bound (n := n) setup source qKem wire index
      (before.beacons.map RegistrationNativePublicOwners.restore) before.environment kind)
  simpa only [RegistrationNativePublicFrontend.handler, RegistrationNativePublicFrontend.beacon,
    RegistrationNativePublicOwners.bundle, RegistrationNativePublicOwners.executeLocal, StateT.run,
    simulateQ_map, Weighted, isQueryBound_map_iff] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.bundleBill' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.bundleBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.outgoing_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.outgoing_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.bundle_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.bundle_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.frontend_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.frontend_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.outgoing_bound includes [
  BeaconcryptCore.Computational.RegistrationNativeTrustedCosts.effect_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.program_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.outgoing_bound,
  BeaconcryptCore.Computational.RegistrationNativeInitCosts.begin_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.bundle_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.program_bound,
  BeaconcryptCore.Computational.RegistrationNativeTrustedCosts.sample_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.frontend_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBundle.bundle_bound,
  BeaconcryptCore.Computational.RegistrationNativeTrustedCosts.embedded_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.outgoing includes [
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.hash,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.logEd]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.bundle includes [
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.outgoing,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.sample,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.updatePhase,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.effect]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.outgoing excludes [
  BeaconcryptCore.Computational.RegistrationNativeMldsa.owned,
  BeaconcryptCore.Computational.RegistrationNativeMldsa.generate]
