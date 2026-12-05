-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemInterface
/-! The actual current persistent root/Extract Book is executable as an ordinary indexed-KEM client with pool-free current-source ambient effects. This transport is valid for the real or R1 Extract service and retains the exact normalized archival handoff. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource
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


abbrev ServiceSpec := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)


open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {Value : Type}

noncomputable def baseOther : QueryImpl
    (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
    (StateT (Client n source × P) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)

noncomputable def implementation (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
    (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup
    (baseOther (n := n) configuration created credential) extractImpl

noncomputable def client (initial : Client n source) (past : Archive) (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    OracleComp (ServiceSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created initial past first after)

noncomputable def observation (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
    (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (implementation configuration created credential extractImpl)
    (client (setup := setup) (checks := checks) created (RegistrationNativeKemServerState.project before.1.1) before.2 first after)).run
      (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1, book))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual root/Extract-instrumented observation has its ordinary KEM client, with the same full private pool and retained prefix Book in either primitive interpretation. -/
theorem instrumented_source (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
    (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    observation configuration created credential extractImpl first after before book =
      RegistrationNativePlatformPublicAdapterArchivalRootSource.observation configuration created credential extractImpl first after before book := by
  have law := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.program_source setup
    (baseOther (n := n) configuration created credential) extractImpl
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created
      (RegistrationNativeKemServerState.project before.1.1) before.2 first after)
    (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1, book)
  have observed := congrArg (Functor.map Prod.fst) law
  simpa only [observation, implementation, client, baseOther,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.observation,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    Functor.map_map, Prod.map, id_eq] using observed

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The complete ordinary-KEM root-aware client internally preserves the same actual current native first/reveal/post run under the real functional root implementation. -/
theorem compiled (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    observation configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac) first after before book =
      RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration created credential first after before := by
  rw [instrumented_source, RegistrationNativePlatformPublicAdapterArchivalRootSource.compiled configuration created credential correct]

/-- The actual initialized-source interface is retained by the ordinary KEM client carrying the complete honest Extract prefix into the disclosure-dependent post phase. -/
theorem source_compiled (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    RegistrationNativePlatformPublicAdapterArchivalKemExecution.sourceGame configuration created credential first after before log =
      observation configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac) first after
        (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log) book := by
  rw [compiled configuration created credential correct, RegistrationNativePlatformPublicAdapterArchivalKemExecution.source_native]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.instrumented_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.instrumented_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.source_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.source_compiled
