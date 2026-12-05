-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
/-! The literal corrected Beacon post-agreement continuation retains actual first-record opening, all failure/abort behavior and assigned-ID installation. Its World-only source proof permits an executable Word continuation with no extra capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation
open RegistrationNativeBeaconFrontend (M Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
variable {n : Nat} {I KemSK E Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def afterAgreement (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (agreed : RustM agreement.AgreementEffect) :
    M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) :=
  match agreed with
  | .fail error => RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error)
  | .div => RegistrationNativeBeaconFrontend.abort owner *> pure .div
  | .ok (.BeaconComplete completed) => do
      let opened ← simulateQ (RegistrationNativeBeaconFrontend.record setup wire) (RegistrationBeaconRecordExecutor.begin completed)
      match opened with
      | .fail error => RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error)
      | .div => RegistrationNativeBeaconFrontend.abort owner *> pure .div
      | .ok (.Err _) => RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)
      | .ok (.Ok established) => RegistrationNativePlatformBeaconFinish.install index owner established
  | .ok _ => RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)

/-- The complete actual post-agreement continuation, including failed opening and failed installation, uses only its literal World operations. -/
theorem quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (agreed : RustM agreement.AgreementEffect) :
    Quiet (afterAgreement (n := n) (Auxiliary := Auxiliary) setup wire index owner agreed) := by
  cases agreed with
  | fail error | div => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
  | ok phase =>
    cases phase <;> first
      | exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
      | apply bind_quiet _ _ (simulate_quiet RegistrationRecordPrimitives.Spec _ (record_quiet setup wire) _)
    intro opened
    cases opened with
    | fail error | div => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
    | ok result =>
      cases result with
      | Err error => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
      | Ok established => exact install_quiet index owner established

/-- The original corrected root-aware source callback factors exactly into its actual logged agreement followed by the literal first-record/installation continuation. -/
theorem source_factor (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime authenticated = (do
      let agreed ← simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime)
        (RegistrationAgreementExecutor.beacon authenticated)
      RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (afterAgreement setup wire index owner agreed)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication
  congr 1
  funext agreed
  cases agreed with
  | fail error | div =>
    simp only [afterAgreement, seqRight_eq_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]
  | ok phase =>
    cases phase <;> simp only [afterAgreement, seqRight_eq_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]
    congr 1
    funext opened
    cases opened with
    | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]
    | ok result =>
      cases result <;> simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure]

/-- The actual post-agreement continuation observes only completion/failure data, so opaque transient input evaluation cannot change it. -/
theorem afterAgreement_eval (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (agreed : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    afterAgreement (n := n) (Auxiliary := Auxiliary) setup wire index owner
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate <$> agreed) =
      afterAgreement setup wire index owner
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame.skeleton <$> agreed) := by
  cases agreed with
  | fail error | div => rfl
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> rfl

noncomputable def word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (agreed : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) :=
  RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
    (afterAgreement setup wire index owner (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame.skeleton <$> agreed))
    (quiet setup wire index owner _)

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {P : Type}

/-- The executable candidate-free Word continuation is the same actual source first-record/open/install/abort computation, with its complete mutable source state and private provider/root history retained. -/
theorem word_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (agreed : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((word setup wire index owner agreed).run owners).run environment)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
          (afterAgreement setup wire index owner (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate <$> agreed))).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [afterAgreement_eval]
  exact RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source setup ambient selected pairs publicKey challenge candidate
    (afterAgreement setup wire index owner (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame.skeleton <$> agreed))
    (quiet setup wire index owner _) owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.source_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.source_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement_eval

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word_source
