-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBuildFlight
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish
/-! The actual complete Finish callback preserves every live Server-token reference in the original in-flight receipt chronology. Preparation and postprocessing change only the tail; the original agreement driver can append root receipts without changing live sessions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens liftOld)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (finishHandler finish)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P Value ι : Type} {base : OracleSpec ι}

private theorem tail_flight_frame (work : StateT (Tail n mlSource KemSK P) ProbComp Value)
    (before : State n mlSource KemSK P) (result : Value × State n mlSource KemSK P)
    (supported : result ∈ support ((fun actual => (actual.1, leave tailLens before actual.2)) <$>
      OracleComp.liftComp (work.run (tail before)) EntrySpec)) : FlightFrame before result.2 := by
  rw [support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  exact ⟨rfl, fun _ present => present⟩

/-- Every actual Finish leaf frames the live-token store and extends only the same root receipt chronology. -/
theorem finish_query_flight_frame (hmac : HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (request : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (before : State n mlSource KemSK P)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Range request ×
      State n mlSource KemSK P)
    (supported : result ∈ support ((finishHandler hmac old setup wire index packet request).run before)) :
    FlightFrame before result.2 := by
  rcases request with prepareRequest | ⟨owner, oneTime, query⟩
  · exact tail_flight_frame _ before result supported
  · rcases query with query | ready
    · rcases query with selected | query
      · exact receive_flight_frame setup.source hmac selected before result supported
      · exact old_flight_frame (old owner oneTime) query before result supported
    · exact tail_flight_frame _ before result supported

/-- The complete original Finish retains all live sessions and every earlier root receipt across its adaptive source leaves. -/
theorem finish_flight_frame (hmac : HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (before : State n mlSource KemSK P)
    (result : RustM (Option Pqxdh.Bytes) × State n mlSource KemSK P)
    (supported : result ∈ support ((finish hmac old setup wire index packet).run before)) :
    FlightFrame before result.2 := by
  refine simulateQ_run_preserves_inv_of_query _ (FlightFrame before) ?_
    _ before (flight_frame_refl before) result supported
  intro request current prior actual called
  exact flight_frame_trans before current actual.2 prior
    (finish_query_flight_frame hmac old setup wire index packet request current actual called)

/-- Actual Finish preserves in-flight coverage of live one-use Server tokens. -/
theorem finish_flight_refs (hmac : HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Pqxdh.Bytes) × State n mlSource KemSK P)
    (supported : result ∈ support ((finish hmac old setup wire index packet).run before)) :
    FlightRefs result.2 :=
  flight_frame_refs before result.2 (finish_flight_frame hmac old setup wire index packet before result supported) prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_query_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_query_flight_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_flight_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_flight_refs
