-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalExecution
/-! Same-run physical source handoff to the archival core. The existing source transport supplies the concrete Rust reply, full terminal physical backend/platform and normalized Capture.complete together; this wrapper removes only the first client's private ledger from its reply. It does not assume or assert a completed World-client first-phase transport. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error S A :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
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

variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
variable {Value : Type}

/-- The actual physical first reply, terminal backend/platform and Capture.complete reveal are transported together, without a success premise. -/
theorem source_handoff
    (work : OracleComp RegistrationNativePlatformPublicAdapterSourceEvents.Spec (Value × RegistrationNativeLedger.State))
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    (fun result => ((RegistrationNativePlatformPublicAdapterArchivalExecution.firstReply result,
        (result.2.1, result.2.2.1)),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential before.1 before.2)) result))) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
        (RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration created credential before log) =
    (fun result => (((.ok result.1.1 : RustM Value), RegistrationNativePlatformPublicAdapterArchivalCore.backend result.2),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (RegistrationNativePlatformPublicAdapterArchivalCore.complete created before.1.1.1 result))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential) work).run
        (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log) := by
  have handoff := RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view configuration created credential work before log
  have reply := congrArg (fun computation =>
    (fun observed => (((fun value => value.1) <$> observed.1.1, observed.1.2), observed.2)) <$> computation) handoff
  have okmap (value : Value × RegistrationNativeLedger.State) :
      (fun value => value.1) <$> (.ok value : RustM _) = (.ok value.1 : RustM Value) := rfl
  simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterArchivalExecution.firstReply, okmap] using reply
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.source_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.source_handoff
