-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
/-! Ordinary native Beacon continuations retain their exact backend and complete earlier dependency Trace. The full actual source backend, including its root/HMAC Book when instantiated, remains in the interpreted state; no root-byte inverse is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Old := RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
variable (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))

/-- An embedded ordinary source leaf retains its entire actual updated backend and leaves the complete collector Trace unchanged. -/
theorem embedded_leaf (selected : (Old (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S) (pastRoots : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.embed selected)).run (before, pastRoots) =
      (fun result => (result.1, result.2, pastRoots)) <$> (implementation (.inl selected)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record, StateT.run]

/-- Every adaptive original ordinary program retains the complete actual backend and the identical full earlier dependency Trace. -/
theorem embedded_program (work : OracleComp (Old (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S) (pastRoots : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed work)).run (before, pastRoots) =
      (fun result => (result.1, result.2, pastRoots)) <$>
        (simulateQ (fun selected => implementation (.inl selected)) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind selected next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [embedded_leaf implementation, bind_map_left, map_bind]
    apply bind_congr
    intro result
    exact ih result.1 result.2

/-- The actual complete outer Beacon compiler for any literal original native continuation is an ordinary-leaf embedding at the exact free-tree level. -/
theorem beacon (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemBeaconCompiler.beacon work)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld,
    RegistrationNativeKemBeaconCompiler.beacon, StateT.run, simulateQ_bind, simulateQ_pure]

/-- Actual terminal abort or known-kernel installation retains the full earlier root Trace while executing its original complete mutable backend update. -/
theorem native_beacon_program (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (before : S) (pastRoots : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work))).run (before, pastRoots) =
      (fun result => (result.1, result.2, pastRoots)) <$>
        (simulateQ (fun selected => implementation (.inl selected))
          (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
            (RegistrationNativeKemBeaconCompiler.beacon work))).run before := by
  rw [beacon]
  exact embedded_program implementation _ before pastRoots

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.embedded_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.embedded_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.embedded_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.embedded_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.native_beacon_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOldTrace.native_beacon_program
