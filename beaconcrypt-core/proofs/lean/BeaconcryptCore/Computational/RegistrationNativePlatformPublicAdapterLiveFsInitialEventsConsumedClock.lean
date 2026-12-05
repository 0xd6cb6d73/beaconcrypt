-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
/-! The same adaptive current source run carries every actual registration-root receipt and complete source material positions through all command classes and literal current-field reads. Read-dependent continuations retain their actual callback choices and complete chronological tape. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


local notation "Clock" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State (n := n) configuration created credential
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- Actual clock and live reads preserve the same maintained callback path, including the admitted challenge Build. -/
theorem clock_program_zero (bit : Bool) (work : OracleComp Combined A)
    (before : Clock) (result : A × Clock)
    (prior : LoggedConsumed configuration created credential before.1.1.1)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration created credential bit)
      work).run before)) :
    LoggedConsumed configuration created credential result.2.1.1.1 := by
  have erased := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.erase
    configuration created credential bit work before
  have actual : (result.1, result.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler configuration created credential bit)
      work).run before.1) := by
    rw [← erased, support_map]
    exact ⟨result, supported, rfl⟩
  obtain ⟨calls, path⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.original_path
    configuration created credential bit work before.1 (result.1, result.2.1) actual
  exact logged_path_zero configuration created credential before.1.1.1 result.2.1.1.1 calls path prior


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.clock_program_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.clock_program_zero
