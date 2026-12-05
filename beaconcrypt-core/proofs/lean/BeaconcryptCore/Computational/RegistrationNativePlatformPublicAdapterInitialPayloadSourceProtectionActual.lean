-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Actual source fixed-DH semantics and the literal free root-request certificate compose in the same physical collector execution. Newly appended roots retain their exact original pre-clear inputs; arbitrary older roots and every mutable source effect remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual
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
/-- Every new root of the literal actual source Server agreement is protected under its selected prekey coordinate, on all results and optional root replies. Source DH semantics, actual admission and private request collection are derived internally. -/
theorem server (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (packet : registration.InitPacket) (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : (RegistrationRootInput.verified packet authenticated).keys.prekey = setup.dh.publicKey scalar)
    (before : RootState × Trace)
    (result : RustM agreement.AgreementEffect × (RootState × Trace))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.interpretation checks rootImplementation)
      (RegistrationAgreementExecutor.server control .Fresh authenticated)).run before)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.Related
      (setup.joint.staticDh created.seed (setup.dh.publicKey scalar)) before.2 result.2.2 := by
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.program_source
    setup.joint created.seed
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.interpretation checks rootImplementation)
    (RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPrimitive.fixed configuration created credential)
    (RegistrationAgreementExecutor.server control .Fresh authenticated)
  rw [← source] at supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.interpretation,
    QueryImpl.simulateQ_compose] at supported
  exact RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.program rootImplementation _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.agreement_program checks _ _
      (RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.server_allowed
        setup.joint setup.dh created.seed scalar control packet authenticated selected)) before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionActual.server
