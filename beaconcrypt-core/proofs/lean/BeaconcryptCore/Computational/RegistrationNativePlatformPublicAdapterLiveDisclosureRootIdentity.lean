-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
import BeaconcryptCore.Computational.RegistrationAgreementIdentityFields
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Actual root-aware Server agreement and mandatory authentication preserve the original decoded Beacon identity through pin checks, replay, reservation, root completion and one-use retention. No caller supplies a token-key or whole-source correspondence equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin
  RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation

local notation "collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual replay-checked agreement keeps the precise authenticated registration identity through every source continuation and root clearing. -/
theorem begin (authenticated : registration.AuthenticatedInit) (before after : RootState × Trace)
    (completed : agreement.ServerAgreement)
    (supported : (.ok (.ServerComplete completed), after) ∈ support
      ((simulateQ collector (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated)).run before)) :
    completed.pending.beacon_identity_public_key = authenticated.registration.beacon_identity_public_key := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.begin, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨selected, _called, continued⟩ := supported
  rw [← QueryImpl.simulateQ_compose, RegistrationReplaySchedule.begin_eq] at continued
  by_cases consumed : selected.1.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) = true
  · simp only [consumed, ite_true, simulateQ_pure, StateT.run_pure, mem_support_pure_iff,
      Prod.mk.injEq] at continued
    cases RustM.ok.inj continued.1
  · simp only [consumed, Bool.false_eq_true, ite_false] at continued
    exact RegistrationAgreementIdentityFields.interpreted_server_identity _ selected.2 after
      selected.1.server.control .Fresh authenticated completed continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal current mandatory authentication callback keeps both authenticated identity fields tied to the actual input packet bytes. -/
theorem authenticate (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : RootState × Trace) (events : List RegistrationAuthenticationFlow.Event)
    (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((simulateQ collector (RegistrationNativePlatformPublicAdapterArchivalRootServer.current (.authenticate pin packet))).run before)) :
    RegistrationAuthenticationParsedIdentity.Matches packet.identity_key authenticated.registration.beacon_identity_public_key ∧
      authentication.OwnedInitFields.identity_public_key authenticated.binding.init_fields =
        .ok authenticated.registration.beacon_identity_public_key := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq : actual.1 = .ok (events, .Accepted authenticated) := congrArg Prod.fst same
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, Functor.map_map, support_map] at called
  obtain ⟨result, reached, projected⟩ := called
  have actualReply : result.1.1 = .ok (events, .Accepted authenticated) :=
    (congrArg Prod.fst projected).trans replyEq
  change ((result.1.1, result.1.2), result.2) ∈ _ at reached
  rw [actualReply] at reached
  exact RegistrationAuthenticationIdentityFields.source setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    RegistrationNativePlatformPublicAdapterRouting.route source.verify pin packet
    before.1.1.1.1.server result.1.2 before.1.1.1.2 result.2 events authenticated reached

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Full replay/reservation/agreement/retention success stores the same completed agreement whose actual root demand was privately recorded. -/
theorem after_authentication (authenticated : registration.AuthenticatedInit)
    (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated)).run before)) :
    ∃ accepted, accepted.pending.beacon_identity_public_key = authenticated.registration.beacon_identity_public_key ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨selected, _selectedCalled, continued⟩ := supported
  by_cases replayed : selected.1.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) = true
  · simp only [replayed, ite_true, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    cases RustM.ok.inj continued.1
  · simp only [replayed, Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, reserved⟩, _reservedCalled, continued⟩ := continued
    cases admitted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases RustM.ok.inj continued.1
    | true =>
      simp only [ite_true, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at continued
      obtain ⟨⟨word, agreed⟩, began, finished⟩ := continued
      cases word with
      | fail error => simp at finished
      | div => simp at finished
      | ok phase =>
        cases phase with
        | ServerComplete accepted =>
          have stored := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.retain configuration created credential accepted agreed after handle finished
          have witnessed := begin configuration created credential authenticated reserved agreed accepted began
          exact ⟨accepted, witnessed, stored.1⟩
        | _ => simp at finished
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual mandatory authentication and pin admission retain the original decoded identity in the same returned token. -/
theorem after_pin (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin checks packet pin)).run before)) :
    ∃ accepted, RegistrationAuthenticationParsedIdentity.Matches packet.identity_key accepted.pending.beacon_identity_public_key ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin] at supported
  | ok optional => cases optional with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin] at supported
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin, simulateQ_bind,
        StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨word, middle⟩, _authenticated, continued⟩ := supported
      cases word with
      | fail error => simp at continued
      | div => simp at continued
      | ok output =>
        rcases output with ⟨events, outcome⟩
        cases outcome with
        | Accepted authenticated =>
          obtain ⟨accepted, identity, stored⟩ := after_authentication configuration created credential authenticated middle after handle continued
          have matching := authenticate configuration created credential pin packet before middle events authenticated _authenticated
          exact ⟨accepted, by rw [identity]; exact matching.1, stored⟩
        | _ => simp at continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Full actual source acceptance derives the retained token and its original decoded identity internally. -/
theorem accept (packet : registration.InitPacket) (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.accept checks packet)).run before)) :
    ∃ accepted, RegistrationAuthenticationParsedIdentity.Matches packet.identity_key accepted.pending.beacon_identity_public_key ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.accept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, _pinCalled, continued⟩ := supported
  exact after_pin configuration created credential packet pin middle after handle continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual parsed-accept counter prefix retains the same successful packet-identity token association. -/
theorem typed_accept (packet : registration.InitPacket) (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before)) :
    ∃ accepted, RegistrationAuthenticationParsedIdentity.Matches packet.identity_key accepted.pending.beacon_identity_public_key ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨_unit, middle⟩, _counterCalled, continued⟩ := supported
  exact accept configuration created credential packet middle after handle continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal current raw Accept parsing either refuses or stores a completed agreement with the actual decoded identity retained. -/
theorem low_accept (input : Slice U8) (before after : RootState × Trace) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation
        (.inl (.inr (.accept input)))).run before)) :
    ∃ packet accepted, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) = some packet ∧
      RegistrationAuthenticationParsedIdentity.Matches packet.identity_key accepted.pending.beacon_identity_public_key ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low,
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter] at supported
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) with
  | none =>
    simp only [parsed, simulateQ_pure, pure_apply, mem_support_pure_iff, Prod.mk.injEq] at supported
    cases supported.1
  | some packet =>
    simp only [parsed, simulateQ_map, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler, map_apply, support_map] at supported
    obtain ⟨⟨word, middle⟩, called, same⟩ := supported
    cases word with
    | fail error =>
      have impossible : (none : Option Nat) = some handle := congrArg Prod.fst same
      cases impossible
    | div =>
      have impossible : (none : Option Nat) = some handle := congrArg Prod.fst same
      cases impossible
    | ok optional =>
      have replyEq : optional = some handle := congrArg Prod.fst same
      subst optional
      have states : middle = after := congrArg Prod.snd same
      subst middle
      obtain ⟨accepted, matching, stored⟩ := typed_accept configuration created credential packet _ after handle called
      exact ⟨packet, accepted, rfl, matching, stored⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.begin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.authenticate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.after_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.after_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.after_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.typed_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.typed_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.low_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentity.low_accept
