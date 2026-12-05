-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary
/-! Actual one-use Build retains the live-token receipt and records it again. The source-local repetition statement is conditional on a reached live atom token; it does not assert that such a token has been reached from initialization. Cold entry states establish the live-reference invariant internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (atomMessages)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
variable {E ι : Type} {base : OracleSpec ι}

/-- The literal cold entry constructor has no live session, so all live references are covered without any source premise. -/
theorem cold_flight_refs (client : RegistrationNativeKemServerState.State n mlSource) (previous : P) :
    FlightRefs (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK) client previous) := by
  intro ready present
  cases present

/-- Taking an actual live token prepends that exact retained source reference. -/
theorem take_flight_receipt (before : State n mlSource KemSK P) (handle : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (live : before.front.sessions[handle]? = some (some ready)) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight =
      ready.reference :: before.inFlight := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, live]

/-- A recorded atom reference appears as the same message in the original raw receipt chronology. -/
theorem flight_atom_member (before : State n mlSource KemSK P) (key : Key)
    (recorded : key ∈ before.inFlight) (atom : key.word = .atom) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key ∈ atomMessages before.inFlight := by
  unfold atomMessages
  apply List.mem_filterMap.mpr
  exact ⟨key, recorded, by rw [atom]⟩

/-- Literal one-use handle consumption preserves coverage of all other live references. -/
theorem take_flight_refs (before : State n mlSource KemSK P) (handle : Nat) (prior : FlightRefs before) :
    FlightRefs (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 := by
  let memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State :=
    { cache := ∅, roots := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots, used := before.inFlight }
  have kept := (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take memo handle before.front prior).1
  intro ready present
  have recorded := kept ready present
  cases found : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front).1 with
  | none => simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take, found] using recorded
  | some moved => simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take, found] using
      (List.mem_cons_of_mem moved.reference recorded)

variable [primitive : AdapterSealPrimitive.Operations]

/-- The actual complete supported Build callback repeats the retained reference of a live token, on all later success, refusal and failure branches. -/
theorem build_flight_receipt (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource) (view : RegistrationNativePlatformSourceSeal.KeyView)
    (failure : primitive.Error) (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (live : before.front.sessions[handle]? = some (some ready))
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal
      setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    result.2.inFlight = ready.reference :: before.inFlight :=
  (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_consumed setup wire credential view failure
    allocation erased reservePeer helper writer hmac handle application before result supported).2.2.trans
      (take_flight_receipt before handle ready live)

/-- A live atom token makes the actual subsequent Build violate raw atom-receipt distinctness; initialized existence is a separate source obligation. -/
theorem build_flight_repeat (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource) (view : RegistrationNativePlatformSourceSeal.KeyView)
    (failure : primitive.Error) (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (prior : FlightRefs before) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (live : before.front.sessions[handle]? = some (some ready)) (atom : ready.reference.word = .atom)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal
      setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    ¬ (atomMessages result.2.inFlight).Nodup := by
  have receipt := build_flight_receipt setup wire credential view failure allocation erased reservePeer helper writer hmac
    handle application before ready live result supported
  have member := flight_atom_member before ready.reference (prior ready (List.mem_of_getElem? live)) atom
  rw [receipt]
  simp only [atomMessages, List.filterMap_cons, atom]
  intro distinct
  exact (List.nodup_cons.mp distinct).1 member

/-- Every complete actual Build result preserves in-flight coverage of all remaining live one-use tokens. -/
theorem build_flight_refs (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource) (view : RegistrationNativePlatformSourceSeal.KeyView)
    (failure : primitive.Error) (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (prior : FlightRefs before) (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal
      setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    FlightRefs result.2 := by
  obtain ⟨⟨control, front⟩, _entries, flight⟩ :=
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_consumed setup wire credential view failure
      allocation erased reservePeer helper writer hmac handle application before result supported
  have sessions := congrArg (fun value => value.sessions) front
  intro ready present
  rw [sessions] at present
  rw [flight]
  exact take_flight_refs before handle prior ready present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cold_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cold_flight_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_flight_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_flight_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_atom_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_atom_member

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_flight_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_flight_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_flight_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_flight_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_flight_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_flight_refs
