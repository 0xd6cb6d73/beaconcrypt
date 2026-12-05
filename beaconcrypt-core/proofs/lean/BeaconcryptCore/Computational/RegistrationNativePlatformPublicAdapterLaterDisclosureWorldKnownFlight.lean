-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownReceipt
/-! The actual entry callback keeps the references of live tokens in its in-flight receipt list. Root queries prepend receipts; old agreement work changes only the tail, and retention uses the recorded reference. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec receive handler)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

def FlightRefs (before : State n mlSource KemSK P) : Prop :=
  ∀ ready, some ready ∈ before.front.sessions → ready.reference ∈ before.inFlight

def FlightFrame (before after : State n mlSource KemSK P) : Prop :=
  after.front.sessions = before.front.sessions ∧
  ∀ key, key ∈ before.inFlight → key ∈ after.inFlight

/-- An unchanged state preserves its sessions and every receipt. -/
theorem flight_frame_refl (before : State n mlSource KemSK P) : FlightFrame before before :=
  ⟨rfl, fun _ present => present⟩

/-- Successive actual receipt frames compose without any distinctness condition. -/
theorem flight_frame_trans (before middle after : State n mlSource KemSK P)
    (first : FlightFrame before middle) (second : FlightFrame middle after) :
    FlightFrame before after :=
  ⟨second.1.trans first.1, fun key present => second.2 key (first.2 key present)⟩

/-- A receipt frame retains coverage of every older live token. -/
theorem flight_frame_refs (before after : State n mlSource KemSK P)
    (frame : FlightFrame before after) (prior : FlightRefs before) : FlightRefs after := by
  intro ready present
  exact frame.2 ready.reference (prior ready (frame.1 ▸ present))

/-- The actual presence receipt preserves all sessions and prepends its reference. -/
theorem remember_flight_frame (key : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (before : State n mlSource KemSK P) : FlightFrame before (remember key output before) :=
  ⟨rfl, fun _ present => List.mem_cons_of_mem key present⟩

/-- Every actual entry-valued presence query preserves older live sessions and receipts, including refusal. -/
theorem receive_flight_frame (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (result : Bool × State n mlSource KemSK P)
    (supported : result ∈ support ((receive source hmac selected).run before)) :
    FlightFrame before result.2 := by
  unfold receive at supported
  simp only [StateT.run] at supported
  split at supported
  · split at supported
    · rw [mem_support_pure_iff] at supported
      cases supported
      exact remember_flight_frame _ _ before
    · rw [support_map] at supported
      obtain ⟨output, _called, rfl⟩ := supported
      exact remember_flight_frame _ output before
  · rw [mem_support_pure_iff] at supported
    cases supported
    exact flight_frame_refl before

/-- Actual old agreement callbacks change only the tail, preserving the exact live store and receipt list. -/
theorem old_flight_frame
    (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (query : Old.Domain) (before : State n mlSource KemSK P)
    (result : Old.Range query × State n mlSource KemSK P)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old query).run before)) :
    FlightFrame before result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld,
    StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact ⟨rfl, fun _ present => present⟩

/-- Arbitrary actual driver work preserves all older sessions and in-flight receipts through its concrete lifted old handler. -/
theorem driver_flight_frame {Value : Type}
    (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) (result : Value × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (handler source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old)) work).run before)) :
    FlightFrame before result.2 := by
  refine simulateQ_run_preserves_inv_of_query _ (FlightFrame before) ?_
    work before (flight_frame_refl before) result supported
  intro query current prior actual called
  apply flight_frame_trans before current actual.2 prior
  rcases query with selected | query
  · exact receive_flight_frame source hmac selected current actual called
  · exact old_flight_frame old query current actual called

/-- The literal replay-aware store retains only references already in the actual in-flight list. -/
theorem retain_flight_refs (before : State n mlSource KemSK P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (prior : FlightRefs before) (active : ready.reference ∈ before.inFlight) :
    match RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain ready before with
    | .ok (_, after) => FlightRefs after
    | _ => True := by
  let receipt : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State :=
    ⟨∅, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots, before.inFlight⟩
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front
  all_goals simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual]
  case ok returned =>
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain
      receipt ready before.front (.ok returned) prior active actual

/-- Every supported actual retained callback preserves coverage of all live tokens, on success, replay refusal, failure and divergence. -/
theorem retained_flight_refs (before : State n mlSource KemSK P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (prior : FlightRefs before) (active : ready.reference ∈ before.inFlight)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) :
    FlightRefs result.2 := by
  have kept := retain_flight_refs before ready prior active
  cases actual : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain ready before
  all_goals simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
    actual, StateT.run, mem_support_pure_iff] at supported
  all_goals cases supported
  case fail | div => exact prior
  case ok returned => simpa only [actual] using kept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_flight_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retain_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retain_flight_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.driver_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.driver_flight_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.old_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.old_flight_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.receive_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.receive_flight_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.remember_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.remember_flight_frame
