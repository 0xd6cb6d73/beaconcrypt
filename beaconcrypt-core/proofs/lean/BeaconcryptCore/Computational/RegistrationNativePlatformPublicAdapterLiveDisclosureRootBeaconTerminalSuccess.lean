-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
/-! Returning actual application bytes from a supported terminal Finish forces a successful completed body result from that same execution. Failure, divergence and empty-result branches retain actual abort effects and return their own constant result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess
variable {n : Nat} {KemSK E Auxiliary Log S A B : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Original" => RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary
local notation "Owners" => RegistrationNativeBeaconFrontend.State source
local notation "Environment" => RegistrationWorldAgreementCompiler.EnvState Auxiliary
local notation "NestedResult" => (((RustM (Option Pqxdh.Bytes) × List Log) × Owners) × Environment) × S

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT T m X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_old_map (observe : A → B) (work : Original A) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) (observe <$> work) =
      observe <$> RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work := by
  funext owners environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld, StateT.run, map_apply, simulateQ_map]

private theorem nested_map (observe : A → B) (work : Original A) (past : List Log)
    (owners : Owners) (environment : Environment) :
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old (E := E) (Log := Log)
      (observe <$> work)).run past).run owners).run environment =
      (fun result => (((observe result.1.1, past), result.1.2), result.2)) <$>
        ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work).run owners).run environment := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old,
    StateT.run_lift, StateT.run_map, bind_pure_comp, lift_old_map, Functor.map_map]

/-- Any actual owner-state effect followed by a literal result returns only that literal result. -/
private theorem effect_value (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (effect : Original Unit) (value : RustM (Option Pqxdh.Bytes))
    (past : List Log) (owners : Owners) (environment : Environment) (before : S) (result : NestedResult)
    (supported : result ∈ support ((simulateQ implementation
      ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old (n := n) (E := E) (Log := Log)
        (effect *> pure value : Original (RustM (Option Pqxdh.Bytes)))).run past).run owners).run environment)).run before)) :
    result.1.1.1.1 = value := by
  have mapped : (effect *> pure value : Original (RustM (Option Pqxdh.Bytes))) = (fun _ : Unit => value) <$> effect := by
    rw [seqRight_eq_bind, bind_pure_comp]
  rw [mapped, nested_map] at supported
  simp only [simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  exact (congrArg (fun reached => reached.1.1.1.1) same).symm

/-- Actual abort retains every interpreted state effect and returns only its own literal result. -/
theorem abort_value (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (value : RustM (Option Pqxdh.Bytes))
    (past : List Log) (owners : Owners) (environment : Environment) (before : S) (result : NestedResult)
    (supported : result ∈ support ((simulateQ implementation
      ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old (n := n) (E := E) (Log := Log)
        (RegistrationNativeBeaconFrontend.abort owner *> pure value : Original (RustM (Option Pqxdh.Bytes)))).run past).run owners).run environment)).run before)) :
    result.1.1.1.1 = value := by
  have mappedAbort : (RegistrationNativeBeaconFrontend.abort owner *> pure value : Original (RustM (Option Pqxdh.Bytes))) =
      (fun _ : Unit => value) <$> RegistrationNativeBeaconFrontend.abort owner := by
    rw [seqRight_eq_bind, bind_pure_comp]
  rw [mappedAbort, nested_map] at supported
  simp only [simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  exact (congrArg (fun reached => reached.1.1.1.1) same).symm

/-- Any supported actual nested terminal returning application bytes had a successful completed body result before terminal installation. -/
theorem terminal (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM RegistrationNativeFinishFactor.Ending) (past : List Log) (owners : Owners)
    (environment : Environment) (before : S) (result : NestedResult) (bytes : Pqxdh.Bytes)
    (supported : result ∈ support ((simulateQ implementation
      ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
        (n := n) (KemSK := KemSK) (E := E) (Auxiliary := Auxiliary) (Log := Log) index owner reply).run past).run owners).run environment)).run before))
    (success : result.1.1.1.1 = .ok (some bytes)) :
    ∃ completed, reply = .ok (.finished (some completed)) := by
  cases reply with
  | fail error =>
    have actual := abort_value implementation owner (.fail error) past owners environment before result supported
    have impossible := actual.symm.trans success
    cases impossible
  | div =>
    have actual := abort_value implementation owner .div past owners environment before result supported
    have impossible := actual.symm.trans success
    cases impossible
  | ok output => cases output with
    | rejected =>
      have actual := effect_value implementation _ (.ok none) past owners environment before result supported
      have impossible := actual.symm.trans success
      cases impossible
    | finished output => cases output with
      | none =>
        have actual := abort_value implementation owner (.ok none) past owners environment before result supported
        have impossible := actual.symm.trans success
        cases impossible
      | some completed => exact ⟨completed, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess.abort_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess.abort_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess.terminal
