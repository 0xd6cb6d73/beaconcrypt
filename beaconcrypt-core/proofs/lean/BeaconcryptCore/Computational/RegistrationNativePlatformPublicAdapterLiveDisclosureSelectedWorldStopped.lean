-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords
/-! An explicit selected-component stop retains the incoming opaque World and the actual platform continuation. Ordinary optional record or formatter failure remains a successful inner reply and retains its updated World. The wrapper changes no query, private component state or platform effect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes (State)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords (Base M)
variable {n : Nat} {P A : Type}

/-- Only the explicit outer stop restores the incoming World; the underlying platform computation is executed unchanged. -/
def retain (work : M n P A) : OptionT (StateT (State n) (Base P)) A := OptionT.mk fun before =>
  (fun result => match result with
    | none => (none, before)
    | some (answer, after) => (some answer, after)) <$> (work.run before).run

/-- The complete primitive tree and platform state are retained by the literal result projection. -/
theorem run (work : M n P A) (before : State n) (platform : P) :
    ((retain work).run.run before).run platform =
      (fun result => ((match result.1 with
        | none => (none, before)
        | some (answer, after) => (some answer, after)), result.2)) <$>
          ((work.run before).run).run platform := by
  change StateT.run ((fun result : Option (A × State n) => match result with
    | none => (none, before)
    | some (answer, after) => (some answer, after)) <$> (work.run before).run) platform = _
  exact StateT.run_map _ _ _

/-- Every successful result, including an ordinary optional failure value, preserves the updated opaque World. -/
theorem success (answer : A) (after before : State n) :
    (retain (fun _ => pure (answer, after) : M n P A)).run.run before = pure (some answer, after) := by
  simp only [retain, StateT.run, OptionT.run_mk, OptionT.run_pure, map_pure]

/-- An explicit component stop preserves the incoming opaque World while executing the actual platform continuation. -/
theorem stopped (continuation : Base P Unit) (before : State n) :
    (retain (fun _ => OptionT.mk ((fun _ => (none : Option (A × State n))) <$> continuation) : M n P A)).run.run before =
      (fun _ => (none, before)) <$> continuation := by
  simp only [retain, StateT.run, OptionT.run_mk, Functor.map_map]

/-- The successful source reply `none` is retained as `some none`, independently of the outer stop marker. -/
theorem optional_failure (after before : State n) :
    (retain (fun _ => pure (none, after) : M n P (Option A))).run.run before = pure (some none, after) :=
  success none after before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.optional_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.optional_failure
