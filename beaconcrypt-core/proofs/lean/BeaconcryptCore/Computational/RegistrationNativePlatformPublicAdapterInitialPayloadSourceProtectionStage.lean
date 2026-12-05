-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthentication
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Actual replay, reservation and one-use retention preserve the same protected pre-clear root occurrence. All failed and unfinished results are retained; source state effects are handled by the actual collector rather than a supplied callback frame. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage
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



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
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

open RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace (Related)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem related_trans (target : Option PqxdhJointIdentity.DhOutput) (before middle after : Trace)
    (first : Related target before middle) (later : Related target middle after) : Related target before after := by
  intro root member
  rcases later root member with old | guarded
  · exact first root old
  · exact Or.inr guarded

private def Frame (scalar : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) A) : Prop :=
  ∀ before result, result ∈ support ((simulateQ collector work).run before) →
    Related (setup.joint.staticDh created.seed (setup.dh.publicKey scalar)) before.2 result.2.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem pure_frame (scalar : PqxdhJointGapDh.ScalarBytes) (value : A) :
    Frame (n := n) configuration created credential scalar (pure value) := by
  intro before result supported
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact fun _ member => Or.inl member

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem bind_frame {B : Type} (scalar : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (next : A → OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) B)
    (first : Frame (n := n) configuration created credential scalar work)
    (later : ∀ value, Frame (n := n) configuration created credential scalar (next value)) :
    Frame (n := n) configuration created credential scalar (work >>= next) := by
  intro before result supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  exact related_trans _ before.2 middle.2.2 result.2.2 (first before middle called) (later middle.1 middle.2 result continued)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem old_frame (scalar : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old
      (n := n) (source := source) (E := E) (KemSK := KemSK)) A) :
    Frame (n := n) configuration created credential scalar
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed work) := by
  intro before result supported
  apply RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.program rootImplementation _ _ _ before result supported
  clear supported
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind selected next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem current_frame (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Frame (n := n) configuration created credential scalar
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.current query) := old_frame (n := n) configuration created credential scalar _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal actual replay lookup followed by the whole source agreement protects every new recorded root, including unsuccessful continuation results. -/
theorem begin (authenticated : registration.AuthenticatedInit) (packet : registration.InitPacket)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (RegistrationRootInput.verified packet authenticated).keys.prekey = setup.dh.publicKey scalar)
    (before : RootState × Trace) (result : RustM agreement.AgreementEffect × (RootState × Trace))
    (supported : result ∈ support ((simulateQ collector
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated)).run before)) :
    Related (setup.joint.staticDh created.seed (setup.dh.publicKey scalar)) before.2 result.2.2 := by
  have framed : Frame (n := n) configuration created credential scalar
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated) := by
    unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.begin
    apply bind_frame (n := n) configuration created credential scalar _ _ (old_frame (n := n) configuration created credential scalar _)
    intro native
    rw [RegistrationReplaySchedule.begin_eq]
    by_cases consumed : native.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) = true
    · simp only [consumed, ite_true, simulateQ_pure]
      exact pure_frame (n := n) configuration created credential scalar _
    · simp only [consumed, Bool.false_eq_true, ite_false]
      intro initial answer called
      apply RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server configuration created credential
        native.server.control authenticated packet scalar selected initial answer
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.interpretation,
        QueryImpl.simulateQ_compose] using called
  exact framed before result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual replay/reservation/agreement/one-use-retention source continuation preserves the protected root occurrence through every failed allocation and every ordinary result. -/
theorem after_authentication (authenticated : registration.AuthenticatedInit) (packet : registration.InitPacket)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (RegistrationRootInput.verified packet authenticated).keys.prekey = setup.dh.publicKey scalar)
    (before : RootState × Trace) (result : RustM (Option Nat) × (RootState × Trace))
    (supported : result ∈ support ((simulateQ collector
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated)).run before)) :
    Related (setup.joint.staticDh created.seed (setup.dh.publicKey scalar)) before.2 result.2.2 := by
  have framed : Frame (n := n) configuration created credential scalar
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication checks authenticated) := by
    unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication
    apply bind_frame (n := n) configuration created credential scalar _ _ (old_frame (n := n) configuration created credential scalar _)
    intro native
    split
    · exact pure_frame (n := n) configuration created credential scalar _
    · apply bind_frame (n := n) configuration created credential scalar _ _ (current_frame (n := n) configuration created credential scalar _)
      intro admitted
      split
      · apply bind_frame (n := n) configuration created credential scalar _ _
          (fun initial answer called => begin configuration created credential authenticated packet scalar selected initial answer called)
        intro completed
        cases completed with
        | fail error | div => exact pure_frame (n := n) configuration created credential scalar _
        | ok phase => cases phase <;> first
          | exact pure_frame (n := n) configuration created credential scalar _
          | exact current_frame (n := n) configuration created credential scalar _
      · exact pure_frame (n := n) configuration created credential scalar _
  exact framed before result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual authentication cut obtains its selected prekey from the original public verified tuple, then protects the original root request through the complete source continuation. -/
theorem after_pin (packet : registration.InitPacket) (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet)).map
      (fun keys => keys.2.prekey) = some (setup.dh.publicKey scalar))
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : RootState × Trace) (result : RustM (Option Nat) × (RootState × Trace))
    (supported : result ∈ support ((simulateQ collector
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin checks packet pin)).run before)) :
    Related (setup.joint.staticDh created.seed (setup.dh.publicKey scalar)) before.2 result.2.2 := by
  cases pin with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact fun _ member => Or.inl member
  | ok pin => cases pin with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact fun _ member => Or.inl member
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, afterChecked⟩, called, continued⟩ := supported
      have early := current_frame (n := n) configuration created credential scalar
        (.authenticate pin packet) before (checked, afterChecked) called
      cases checked with
      | fail error | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
        exact early
      | ok response =>
        rcases response with ⟨events, phase⟩
        cases phase
        case Accepted authenticated =>
          have tuple := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthentication.accepted
            configuration created credential pin packet before afterChecked events authenticated called
          have mapped := congrArg (Option.map (fun keys => keys.2.prekey)) tuple
          simp only [Option.map_some] at mapped
          have coordinate : (RegistrationRootInput.verified packet authenticated).keys.prekey = setup.dh.publicKey scalar :=
            Option.some.inj (mapped.symm.trans selected)
          exact related_trans _ before.2 afterChecked.2 result.2.2 early
            (after_authentication configuration created credential authenticated packet scalar coordinate afterChecked result continued)
        all_goals
          simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
          cases continued
          exact early

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Complete actual typed Accept includes the parsed-attempt counter, pin lookup, mandatory authentication, replay, allocation and retention. Its new root requests are protected at the public selected-prekey coordinate, including failed publication-independent source paths. -/
theorem typed_accept (packet : registration.InitPacket) (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet)).map
      (fun keys => keys.2.prekey) = some (setup.dh.publicKey scalar))
    (before : RootState × Trace) (result : RustM (Option Nat) × (RootState × Trace))
    (supported : result ∈ support ((simulateQ collector
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before)) :
    Related (setup.joint.staticDh created.seed (setup.dh.publicKey scalar)) before.2 result.2.2 := by
  have framed : Frame (n := n) configuration created credential scalar
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet) := by
    unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept
    apply bind_frame (n := n) configuration created credential scalar _ _ (old_frame (n := n) configuration created credential scalar _)
    intro _
    unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.accept
    apply bind_frame (n := n) configuration created credential scalar _ _ (current_frame (n := n) configuration created credential scalar _)
    intro pin
    exact fun initial answer called => after_pin configuration created credential packet scalar selected pin initial answer called
  exact framed before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.begin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.after_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.after_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.after_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.typed_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionStage.typed_accept
