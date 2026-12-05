-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The complete current pin/authentication/replay/reservation/agreement/retention path stores the full actual completed registration at its returned handle. The same private source root-demand witness survives retention; no root-byte inference or callback realization premise supplies it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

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



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation

local notation "collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual successful source retention stores the complete reached agreement at its returned handle while retaining all private dependency receipts. -/
theorem retain (accepted : agreement.ServerAgreement) (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector (RegistrationNativePlatformPublicAdapterArchivalRootServer.current (.retain accepted))).run before)) :
    (after.1.1.1.1.server.sessions[handle]?) = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      after.2 = before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq : actual.1 = .ok (some handle) := congrArg Prod.fst same
  have traceEq : after.2 = before.2 := (congrArg (fun result => result.2.2) same).symm
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformServerSdk.liftNative,
    RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore,
    StateT.run, Functor.map_map] at called
  by_cases replayed : before.1.1.1.1.server.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = true
  · rw [RegistrationReplaySchedule.consume_replayed accepted _ replayed] at called
    simp only [map_pure, simulateQ_pure, pure_apply, mem_support_pure_iff] at called
    have impossible := replyEq.symm.trans (congrArg Prod.fst called)
    change RustM.ok (some handle) = RustM.ok none at impossible
    have bad : (some handle : Option Nat) = none := RustM.ok.inj impossible
    cases bad
  · have fresh : before.1.1.1.1.server.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = false := by
      simpa only [Bool.not_eq_true] using replayed
    rw [RegistrationReplaySchedule.consume_fresh accepted _ fresh] at called
    simp only [map_pure, simulateQ_pure, pure_apply, mem_support_pure_iff] at called
    have identifier : handle = before.1.1.1.1.server.sessions.length :=
      Option.some.inj (RustM.ok.inj (replyEq.symm.trans (congrArg Prod.fst called)))
    rw [called] at same
    have sessions := congrArg (fun value => value.2.1.1.1.1.server.sessions) same
    change before.1.1.1.1.server.sessions ++ [some (⟨accepted⟩ : peer.ConsumedRegistration)] =
      after.1.1.1.1.server.sessions at sessions
    refine ⟨?_, traceEq⟩
    rw [← sessions, identifier]
    simp

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Full replay/reservation/agreement/retention success stores the same completed agreement whose actual root demand was privately recorded. -/
theorem after_authentication (authenticated : registration.AuthenticatedInit)
    (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated)).run before)) :
    ∃ accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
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
          have stored := retain configuration created credential accepted agreed after handle finished
          have witnessed := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.begin checks rootImplementation
            authenticated reserved agreed accepted began
          rw [stored.2]
          exact ⟨accepted, witnessed, stored.1⟩
        | _ => simp at finished

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Mandatory actual authentication and pin admission lead to the same root-backed retained token. -/
theorem after_pin (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin checks packet pin)).run before)) :
    ∃ accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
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
        rcases output with ⟨_events, outcome⟩
        cases outcome with
        | Accepted authenticated =>
          exact after_authentication configuration created credential authenticated middle after handle continued
        | _ => simp at continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Full actual source acceptance derives the retained token and its same reached private root request/reply internally. -/
theorem accept (packet : registration.InitPacket) (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.accept checks packet)).run before)) :
    ∃ accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.accept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, _pinCalled, continued⟩ := supported
  exact after_pin configuration created credential packet pin middle after handle continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual parsed-accept counter prefix retains the same successful root-backed token association. -/
theorem typed_accept (packet : registration.InitPacket) (before after : RootState × Trace) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ collector
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before)) :
    ∃ accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨_unit, middle⟩, _counterCalled, continued⟩ := supported
  exact accept configuration created credential packet middle after handle continued


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.after_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.after_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.after_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.typed_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.typed_accept
