-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient
/-! The actual current first/reveal/post observation has an internally constructed honest-root/public-HMAC instrumentation retaining one complete prefix Book into the adaptive post phase. Real erasure preserves the actual source execution; no R1 security bound or secret-independent selected-cut theorem is asserted here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource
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


abbrev ServiceSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)

open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {Value : Type}

noncomputable def implementation (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
    (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp)) :
    QueryImpl (ServiceSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT ((Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) ×
        RegistrationNativePlatformPublicAdapterArchivalRootService.State) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation (n := n)
    (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation (n := n) configuration created credential) setup extractImpl

noncomputable def observation (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
    (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (implementation (n := n) configuration created credential extractImpl)
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created
      (RegistrationNativeKemServerState.project before.1.1) before.2 first after)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1, book)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The entire real instrumented observation erases to the exact internally proved current native run, normalized reveal and adaptive post service for arbitrary prior histories. -/
theorem compiled (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    observation configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac) first after before book =
      RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration created credential first after before := by
  have law := RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real (n := n)
    (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation (n := n) configuration created credential) setup correct
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created
      (RegistrationNativeKemServerState.project before.1.1) before.2 first after)
    (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1, book)
  rw [RegistrationNativePlatformPublicAdapterArchivalRootClient.client_real] at law
  have observed := congrArg (Functor.map Prod.fst) law
  rw [RegistrationNativePlatformPublicAdapterArchivalKemExecution.compiled]
  simpa only [observation, implementation, Functor.map_map, Prod.map, id_eq] using observed

/-- The same actual current source first run and complete archival handoff have the explicit persistent honest-Extract/public-HMAC Book, without a caller whole-source simulation premise. -/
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource.source_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource.source_compiled
