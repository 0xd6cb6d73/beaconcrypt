-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownFlight
/-! The original Server entry and replay-aware retention keep every retained root reference in the same actual in-flight receipt list. The handler below is the restriction of the accepted Current handler to driver and retention queries. -/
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

/-- The driver and retention part of the actual Current handler, with every other source state coordinate retained. -/
noncomputable def retention (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp)) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .inl query => handler source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old) query
  | .inr ready => fun before => OracleComp.liftComp
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before) EntrySpec

/-- Restricting the original driver lift recovers exactly its entry-valued memo handler. -/
theorem retention_driver {Value : Type}
    (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) :
    (simulateQ (retention source hmac old)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work)).run before =
    (simulateQ (handler source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old)) work).run before := by
  rw [← QueryImpl.simulateQ_compose]
  have same : (retention source hmac old ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift) =
      handler source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old) := by
    funext query current
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      simulateQ_spec_query, retention]
  rw [same]

private theorem pure_refs {Value : Type} (value : Value) (before : State n mlSource KemSK P)
    (prior : FlightRefs before) (result : Value × State n mlSource KemSK P)
    (supported : result ∈ support (pure (value, before) : OracleComp EntrySpec _)) :
    FlightRefs result.2 := by
  rw [mem_support_pure_iff] at supported
  cases supported
  exact prior

/-- The original retention continuation uses the reference recorded by the actual driver, with all other completion and Rust outcome branches unchanged. -/
theorem retention_finish (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (outcome : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (rooted : FlightOutcomeRooted before outcome)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (retention source hmac old)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish outcome)).run before)) :
    FlightRefs result.2 := by
  cases outcome with
  | fail error => exact pure_refs _ before prior result supported
  | div => exact pure_refs _ before prior result supported
  | ok outcome =>
    cases outcome with
    | native frame => exact pure_refs _ before prior result supported
    | completed word completion =>
      cases completion with
      | rejected state => exact pure_refs _ before prior result supported
      | beacon ready => exact pure_refs _ before prior result supported
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_spec_query, retention, StateT.run, support_liftComp] at supported
        exact retained_flight_refs before ready prior rooted result supported

/-- The actual Server driver and one-use retention preserve in-flight coverage; the fresh retained reference comes from that driver's presence receipt. -/
theorem retention_client (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ (retention source hmac old)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run before)) :
    FlightRefs result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, retention_driver, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, middle⟩, driven, rest⟩ := supported
  exact retention_finish source hmac old outcome middle
    (flight_frame_refs before middle
      (driver_flight_frame source hmac old _ before (outcome, middle) driven) prior)
    (flight_server source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old)
      control status authenticated before (outcome, middle) driven) result rest

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention_driver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention_driver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retention_finish
