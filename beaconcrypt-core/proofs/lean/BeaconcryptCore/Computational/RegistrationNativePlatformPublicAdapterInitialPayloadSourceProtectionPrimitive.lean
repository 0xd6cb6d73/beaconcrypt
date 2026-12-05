-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The literal physical root-aware source fixes every local-identity DH reply to the constructor seed and requested peer, including the private root collector. This source law preserves the actual request and mutable state and discharges the fixed-DH specialization internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual current source classical leaf returns its fixed optional DH word beside the complete private source, root Book and collector poststate. -/
theorem core_reply (peer : Array U8 32#usize) (before : RootState × Trace) :
    Prod.fst <$> (simulateQ collector
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore (n := n) (source := source) (E := E) checks
        (.dh ⟨.LocalIdentity, peer⟩))).run before =
      pure (RegistrationAgreementRoot.nativeOption
        ((setup.joint.staticDh created.seed (PqxdhPhase2GapDhSource.peer peer)).map PqxdhRootTableInitialization.rootArray)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore,
    RegistrationNativeKemServerInterface.primitive, QueryImpl.compose,
    RegistrationNativeKemInterface.server, RegistrationNativeKemInterface.other,
    RegistrationNativeKemServerInterface.lift,
    simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other,
    RegistrationNativeKemBackend.serverOther, RegistrationNativeKemInterface.OtherRequest.primitive,
    RegistrationServerRoleBackend.native, StateT.run, pure_apply,
    map_pure]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual logged root-aware agreement supplies its own fixed-DH law, for arbitrary preceding native, pool, root-cache and collector states. No callback equation is assumed. -/
theorem fixed : RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.Fixed setup.joint created.seed
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.interpretation checks rootImplementation) := by
  intro peer before result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.interpretation,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨logged, _called, continued⟩ := supported
  have projected : result.1 ∈ support (Prod.fst <$> (simulateQ collector
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore checks (.dh ⟨.LocalIdentity, peer⟩))).run logged.2) := by
    rw [support_map]
    exact ⟨result, continued, rfl⟩
  rw [core_reply configuration created credential peer logged.2] at projected
  simpa only [mem_support_pure_iff] using projected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive.core_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive.core_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive.fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive.fixed
