-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsOpeningCoins
/-! Actual output-fed opening, settlement and installation make zero operational Env coin requests. Abort and installation retain their administrative World capabilities, every failure branch and the complete native state. -/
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

private theorem frontend_bind_coins (work : Frontend n KemSK source X)
    (next : X → Frontend n KemSK source Y) (firstCap secondCap : Nat)
    (first : ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) .coin) firstCap)
    (second : ∀ value owners environment, (((next value).run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) .coin) secondCap)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((work >>= next).run owners).run environment).IsQueryBoundP (TrustedEffect (KemSK := KemSK) .coin) (firstCap + secondCap) := by
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (first owners environment)
  rintro result _
  exact second result.1.1 result.1.2 result.2

private theorem abort_frontend_coins (owner : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  simp [RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    StateT.run_lift, bind_pure_comp, TrustedEffect, PqxdhRecordLiftInterface.effectKind]

private theorem install_frontend_coins (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : registration.CompletedBeacon) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) index owner completed).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  refine frontend_bind_coins _ _ 0 0 ?_ ?_ owners environment
  · intro owners environment
    simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, TrustedEffect, PqxdhRecordLiftInterface.effectKind]
  · intro installed owners environment
    cases installed with
    | false =>
      simpa only [Bool.false_eq_true, ite_false, seqRight_eq_bind, bind_pure_comp,
        StateT.run_map, isQueryBoundP_map_iff] using abort_frontend_coins owner owners environment
    | true => simp [RegistrationNativeBeaconFrontend.updatePhase]

private theorem settle_frontend_coins (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle
      (n := n) (KemSK := KemSK) index owner opened).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  cases opened with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle,
      seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using abort_frontend_coins owner owners environment
  | ok result => cases result with
    | Err error =>
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle,
        seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
        using abort_frontend_coins owner owners environment
    | Ok completed => exact install_frontend_coins index owner completed owners environment

/-- The actual entry-fed opening, settlement and installation make zero operational Env coin requests, including missing entries and all abort/refusal outcomes. -/
theorem entry_after_frontend_coins (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
      (n := n) (mlSource := source) setup wire index owner ready output).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
  split
  · simpa only [seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using abort_frontend_coins owner owners environment
  · simpa only [seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using abort_frontend_coins owner owners environment
  · exact frontend_bind_coins _ _ 0 0 (opening_frontend_coins setup wire _ _)
      (fun opened => settle_frontend_coins index owner opened) owners environment
  · simpa only [seqRight_eq_bind, bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
      using abort_frontend_coins owner owners environment

/-- The actual external post tail keeps zero operational coin cost through World-only restriction, slot routing and complete native state restoration. -/
theorem post_tail_coins {P : Type} (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
      (n := n) (P := P) slot setup wire index owner ready output).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 :=
  frontend_effect .coin slot _ _ 0 (entry_after_frontend_coins setup wire index owner ready output) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.entry_after_frontend_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.entry_after_frontend_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.post_tail_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.post_tail_coins
