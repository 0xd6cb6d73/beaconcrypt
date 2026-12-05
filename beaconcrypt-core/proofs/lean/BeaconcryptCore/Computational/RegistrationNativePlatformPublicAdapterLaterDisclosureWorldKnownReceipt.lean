-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo
/-! Successful entry-valued root-reference driving retains the exact key in the actual in-flight receipt list. This follows the executable presence leaf and driver; memo value reuse does not erase a repeated receipt. -/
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
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec receive handler)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem map_apply {T X Y : Type} (change : X → Y)
    (work : StateT T (OracleComp EntrySpec) X) (before : T) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

/-- Each successful original presence leaf records its exact public reference descriptor, on hits as well as misses. -/
theorem receive_member (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (result : Bool × State n mlSource KemSK P)
    (supported : result ∈ support ((receive source hmac selected).run before))
    (present : result.1 = true) :
    RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2 ∈ result.2.inFlight := by
  unfold receive at supported
  simp only [StateT.run] at supported
  split at supported
  · split at supported
    · rw [mem_support_pure_iff] at supported
      cases supported
      exact List.mem_cons_self
    · rw [support_map] at supported
      obtain ⟨output, _called, rfl⟩ := supported
      exact List.mem_cons_self
  · rw [mem_support_pure_iff] at supported
    cases supported
    cases present

def FlightRooted (before : State n mlSource KemSK P) : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion → Prop
  | .rejected _ => True
  | .server ready => ready.reference ∈ before.inFlight
  | .beacon ready => ready.reference ∈ before.inFlight

/-- The actual reference root leaf produces only Server/Beacon references recorded by that same memo query. -/
theorem flight_root_program (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) (other : QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (before : State n mlSource KemSK P)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion × (State n mlSource KemSK P))
    (supported : result ∈ support ((simulateQ (handler source hmac other)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before)) :
    FlightRooted result.2 result.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    handler, StateT.run, map_apply, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  change FlightRooted actual.2 (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word actual.1)
  cases marked : actual.1 with
  | false =>
    cases candidate : pending.candidate <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
        Bool.false_eq_true, ite_false, candidate, FlightRooted]
  | true =>
    have witnessed := receive_member source hmac (pending, word) before actual called marked
    cases candidate : pending.candidate <;>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
        marked, ite_true, candidate, FlightRooted] using witnessed

def FlightOutcomeRooted (before : State n mlSource KemSK P) : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome → Prop
  | .ok (.completed _ completion) => FlightRooted before completion
  | _ => True

/-- Every completed root-reference driver result belongs to the same concrete memo; failures and unfinished source phases remain unchanged. -/
theorem flight_drive (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) (other : QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : State n mlSource KemSK P)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × (State n mlSource KemSK P))
    (supported : result ∈ support ((simulateQ (handler source hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    FlightOutcomeRooted result.2 result.1 := by
  induction fuel generalizing frame before result with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    trivial
  | succ fuel ih =>
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact flight_root_program source hmac other _ word before actual called
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, after⟩, _called, rest⟩ := supported
      cases reply with
      | ok next => exact ih next after result rest
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        trivial
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        trivial


/-- Literal admission and its bounded driver record every completed source reference in the actual entry receipt list. -/
theorem flight_admission (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (fuel : Nat) (entry : RustM agreement.AgreementEffect) (word : RegistrationNativeSecretWord.Word)
    (before : State n mlSource KemSK P)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (handler source hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run before)) :
    FlightOutcomeRooted result.2 result.1 := by
  cases entry with
  | ok phase => exact flight_drive source hmac other fuel ⟨phase, word⟩ before result supported
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    trivial

/-- The actual Server entry path gives the same in-flight membership receipt before one-use retention. -/
theorem flight_server (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : State n mlSource KemSK P)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (handler source hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    FlightOutcomeRooted result.2 result.1 :=
  flight_admission source hmac other 9 (agreement.begin_server_agreement control status authenticated)
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.receive_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.receive_member

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRooted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightOutcomeRooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightOutcomeRooted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_root_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_root_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_server
