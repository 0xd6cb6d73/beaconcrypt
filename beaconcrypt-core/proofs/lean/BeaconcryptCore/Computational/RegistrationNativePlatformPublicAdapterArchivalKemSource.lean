-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler
/-! Actual current low source callbacks compile to ordinary indexed KEM replies, with no private sampler-cost result. The full Native/platform observation and separate generated pool are preserved under the proved uniform-only projection; this is a local source construction, not a caller whole-run equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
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


open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev Client (n : Nat) (source : RegistrationNativeMldsa.Source) := RegistrationNativeKemServerState.State n source


abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK
abbrev Backend := ((Client n source × P) × PqxdhLiveKemBirth.Pool KemSK)

noncomputable def implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT (Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)

noncomputable def free : QueryImpl LowSpec (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun selected =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter selected))

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Each current low source callback has its internally constructed ordinary indexed KEM client and exact operational/platform result. -/
theorem query (selected : LowSpec.Domain) (before : RegistrationNativeExperiment.State n KemSK source × P) :
    (simulateQ (implementation configuration created credential) (free (setup := setup) (checks := checks) selected)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project <$>
        (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential selected).run before := by
  have callbacks := RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional
  have actual : RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel (n := n) configuration created credential selected =
      RegistrationNativePlatformPackedState.pack
        (simulateQ (RegistrationNativePlatformOrdinaryExperiment.handler setup checks RegistrationNativeConcreteCodec.wire
          RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
          configuration.keyView configuration.sealFailure
          (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets))
          (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter selected))) := by
    unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel
    rw [QueryImpl.apply_compose, ← RegistrationNativePlatformPackedState.simulate_pack]
    unfold RegistrationNativePlatformPublicAdapterDispatcherCore.native
      RegistrationNativePlatformPublicAdapterRawModel.raw RegistrationNativePlatformPublicAdapterRawModel.typed
    rw [QueryImpl.simulateQ_compose, callbacks]
  rw [actual]
  exact RegistrationNativePlatformPublicAdapterArchivalKemTyped.program_source setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) _ before.1 before.2

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The complete adaptive current low source first phase uses the same derived ordinary indexed KEM program and persistent operational/platform state. -/
theorem program {Value : Type} (work : OracleComp LowSpec Value)
    (before : RegistrationNativeExperiment.State n KemSK source × P) :
    (simulateQ (implementation configuration created credential)
      (simulateQ (free (setup := setup) (checks := checks)) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential) work).run before := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential)
    (fun selected => simulateQ (implementation configuration created credential) (free (setup := setup) (checks := checks) selected))
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project
    (fun selected before => (query configuration created credential selected before).symm) work before
  rw [← QueryImpl.simulateQ_compose]
  exact same.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource.program
