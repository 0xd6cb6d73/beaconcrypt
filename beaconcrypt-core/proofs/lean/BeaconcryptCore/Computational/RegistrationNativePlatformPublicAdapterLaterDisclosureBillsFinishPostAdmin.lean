-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsOpeningAdmin
/-! Actual output-fed settlement and installation retain their administrative World requests. The source abort costs one request, installation may add its failed-install abort, and all outcomes keep the complete native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (Frontend)
variable {n : Nat} {I KemSK X Y : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem frontend_bind_admin (work : Frontend n KemSK source X)
    (next : X → Frontend n KemSK source Y) (firstCap secondCap : Nat)
    (first : ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) .administrative) firstCap)
    (second : ∀ value owners environment, (((next value).run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) .administrative) secondCap)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((work >>= next).run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) .administrative) (firstCap + secondCap) := by
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (first owners environment)
  rintro result _
  exact second result.1.1 result.1.2 result.2

private theorem abort_frontend_admin (owner : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 1 := by
  simp [RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    StateT.run_lift, bind_pure_comp, TrustedEffect, PqxdhRecordLiftInterface.effectKind]

private theorem install_frontend_admin (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : registration.CompletedBeacon) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) index owner completed).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 2 := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  refine frontend_bind_admin _ _ 1 1 ?_ ?_ owners environment
  · intro owners environment
    simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, TrustedEffect, PqxdhRecordLiftInterface.effectKind]
  · intro installed owners environment
    cases installed with
    | false =>
      simpa only [Bool.false_eq_true, ite_false, seqRight_eq_bind, bind_pure_comp,
        StateT.run_map, isQueryBoundP_map_iff] using abort_frontend_admin owner owners environment
    | true => simp [RegistrationNativeBeaconFrontend.updatePhase]

private theorem settle_frontend_admin (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle
      (n := n) (KemSK := KemSK) index owner opened).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 2 := by
  cases opened with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle,
      seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using (abort_frontend_admin owner owners environment).mono (by decide)
  | ok result => cases result with
    | Err error =>
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle,
        seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
        using (abort_frontend_admin owner owners environment).mono (by decide)
    | Ok completed => exact install_frontend_admin index owner completed owners environment

/-- The actual entry-fed opening, settlement and installation make at most two administrative World requests, including missing entries and all abort/refusal outcomes. -/
theorem entry_after_frontend_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
      (n := n) (mlSource := source) setup wire index owner ready output).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 2 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
  split
  · simpa only [seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using (abort_frontend_admin owner owners environment).mono (by decide)
  · simpa only [seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using (abort_frontend_admin owner owners environment).mono (by decide)
  · exact frontend_bind_admin _ _ 0 2 (opening_frontend_admin setup wire _ _)
      (fun opened => settle_frontend_admin index owner opened) owners environment
  · simpa only [seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using (abort_frontend_admin owner owners environment).mono (by decide)

/-- The actual external post tail retains its two-request administrative allowance through World-only restriction, slot routing and complete native state restoration. -/
theorem post_tail_admin {P : Type} (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
      (n := n) (P := P) slot setup wire index owner ready output).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 2 :=
  frontend_effect .administrative slot _ _ 2 (entry_after_frontend_admin setup wire index owner ready output) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.entry_after_frontend_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.entry_after_frontend_admin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.post_tail_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.post_tail_admin
