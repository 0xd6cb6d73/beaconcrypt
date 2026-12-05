-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExperiment
/-! Removing the private dispatch clock, read chronology and disclosure history from an embedded initial-payload client preserves its complete original source execution. The original private challenge snapshot and terminal failure or divergence remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects M run)
open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution (Platform)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

/-- Exactly three private metadata layers are removed; the original source outcome and private challenge are retained. -/
theorem no_read_run (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) :
    (fun output => RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output))) <$>
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration created bit)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK)) work)) before =
    run (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit) work)
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before))) := by
  simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed,
    RegistrationNativePlatformPublicAdapterLiveDisclosure.embedded_program] using
    (congrArg (fun action => RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$> action)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.erase_chronology configuration created bit
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK)) work) before)).trans
      ((congrArg (fun operation => RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
          run operation (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore
            (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)))
        (RegistrationNativePlatformPublicAdapterLiveDisclosure.embedded_program configuration.view configuration.views
          (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
            (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit) work)).trans
        (RegistrationNativePlatformPublicAdapterLiveDisclosure.program_no_disclosure
          (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
            (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit) work
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore
            (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before))))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_run
