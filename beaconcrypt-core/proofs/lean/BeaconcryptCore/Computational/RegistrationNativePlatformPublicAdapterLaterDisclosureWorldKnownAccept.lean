-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownRetention
/-! The complete original Current Accept preserves the actual in-flight coverage of live one-use tokens. Authentication, reservation, pins, counters and all refusal and Rust outcome branches keep their source order and state. -/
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

section Current
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}
variable (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
variable (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
variable (reserveRegistration : StateT P ProbComp Bool)

/-- The actual Current retention lift is exactly the checked driver/retention restriction. -/
theorem current_retention {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec Value)
    (before : State n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
      source hmac old setup codec route verify reserveRegistration)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift work)).run before =
    (simulateQ (retention source hmac old) work).run before := by
  rw [← QueryImpl.simulateQ_compose]
  have same : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
      source hmac old setup codec route verify reserveRegistration ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift) =
      retention source hmac old := by
    funext query previous
    rcases query with query | ready
    all_goals simp only [QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler,
      retention]
  rw [same]

/-- Every original Current side query preserves the live sessions and exact in-flight list. -/
theorem side_flight_frame
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : State n mlSource KemSK P)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request × State n mlSource KemSK P)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.side
        setup codec route verify reserveRegistration request).run before)) :
    FlightFrame before result.2 := by
  cases request
  all_goals simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.side,
    StateT.run, support_map, mem_support_pure_iff] at supported
  case view | tick | pin =>
    cases supported
    exact ⟨rfl, fun _ present => present⟩
  case authenticate | reserve =>
    obtain ⟨actual, _called, rfl⟩ := supported
    exact ⟨rfl, fun _ present => present⟩

/-- The original side-query lift preserves in-flight coverage in the full Current handler. -/
theorem current_boundary_refs
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
        source hmac old setup codec route verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary request)).run before)) :
    FlightRefs result.2 :=
  flight_frame_refs before result.2
    (side_flight_frame setup codec route verify reserveRegistration request before result (by
      simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler]
        using supported)) prior

/-- Both actual replay branches preserve coverage, and the fresh branch derives its new-reference receipt from the original Server client. -/
theorem current_begin_refs (authenticated : registration.AuthenticatedInit)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
        source hmac old setup codec route verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) :
    FlightRefs result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨view, middle⟩, viewed, rest⟩ := supported
  have kept := current_boundary_refs source hmac old setup codec route verify reserveRegistration
    .view before prior (view, middle) viewed
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    cases rest
    exact kept
  · rw [current_retention source hmac old setup codec route verify reserveRegistration] at rest
    exact retention_client source hmac old view.control .Fresh authenticated middle kept result rest

/-- Authentication's original replay and stateful reservation branches keep every live token covered. -/
theorem current_after_auth_refs (authenticated : registration.AuthenticatedInit)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
        source hmac old setup codec route verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before)) :
    FlightRefs result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨view, middle⟩, viewed, rest⟩ := supported
  have kept := current_boundary_refs source hmac old setup codec route verify reserveRegistration
    .view before prior (view, middle) viewed
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    cases rest
    exact kept
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨⟨admitted, after⟩, reserved, rest⟩ := rest
    have covered := current_boundary_refs source hmac old setup codec route verify reserveRegistration
      .reserve middle kept (admitted, after) reserved
    cases admitted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
      cases rest
      exact covered
    | true =>
      exact current_begin_refs source hmac old setup codec route verify reserveRegistration
        authenticated after covered result rest

/-- The exact pin and authentication outcomes preserve coverage through the original Current continuation. -/
theorem current_after_pin_refs (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
        source hmac old setup codec route verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) :
    FlightRefs result.2 := by
  cases pin with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | ok optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact prior
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, middle⟩, called, rest⟩ := supported
      have kept := current_boundary_refs source hmac old setup codec route verify reserveRegistration
        (.authenticate pin packet) before prior (checked, middle) called
      cases checked with
      | fail error | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        exact kept
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication
        case Accepted authenticated =>
          exact current_after_auth_refs source hmac old setup codec route verify reserveRegistration
            authenticated middle kept result rest
        all_goals
          simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
          cases rest
          exact kept

/-- The original pin-query wrapper preserves every live token's actual receipt. -/
theorem current_accept_refs (packet : registration.InitPacket)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler
        source hmac old setup codec route verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)).run before)) :
    FlightRefs result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, pinned, rest⟩ := supported
  exact current_after_pin_refs source hmac old setup codec route verify reserveRegistration packet pin
    middle (current_boundary_refs source hmac old setup codec route verify reserveRegistration
      .pin before prior (pin, middle) pinned) result rest

/-- The complete actual entry Accept preserves coverage of every live token through all original source effects and outcomes. -/
theorem accept_flight_refs (packet : registration.InitPacket)
    (before : State n mlSource KemSK P) (prior : FlightRefs before)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept
        source hmac old setup codec route verify reserveRegistration packet).run before)) :
    FlightRefs result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨tickReply, middle⟩, ticked, rest⟩ := supported
  exact current_accept_refs source hmac old setup codec route verify reserveRegistration packet
    middle (current_boundary_refs source hmac old setup codec route verify reserveRegistration
      .tick before prior (tickReply, middle) ticked) result rest

end Current
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_retention' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_retention

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_boundary_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_boundary_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.side_flight_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.side_flight_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_begin_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_begin_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_accept_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_accept_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_after_auth_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_after_auth_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_after_pin_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_after_pin_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_flight_refs
