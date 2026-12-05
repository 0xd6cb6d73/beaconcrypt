-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Private dependency collection composes with the actual current low source via the existing root-aware compiler. It preserves complete protocol/platform/pool fields under the existing uniform-count projection, with no supplied whole-run source equation. A joint full high source graph invariant is a separate composition step. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource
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



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

noncomputable def handler := RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.interpreter rootImplementation

noncomputable def compile (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) := RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.compile (n := n) (source := source) (E := E) setup checks

def erase (current : RootState × Trace) : Backend := current.1.1

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Removing only private source root/clock metadata retains the actual current native protocol, private pool, platform and full World fields under the established uniform-count projection. The source connection is derived internally from the actual callback compiler. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp Low A) (before : NativeState × P) (book : Book) (trace : Trace) :
    Prod.map id (erase (n := n) (source := source) (P := P) (KemSK := KemSK)) <$>
      (simulateQ (handler configuration created credential) (simulateQ (compile (n := n) (source := source) (E := E) setup checks) work)).run
        ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential) work).run before := by
  have collected := RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.compiled_source setup checks rootImplementation work
    ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace)
  have observed := congrArg (fun action => Prod.map id Prod.fst <$> action) collected
  rw [RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real _ setup correct,
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_program_real,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.program configuration created credential] at observed
  simpa only [handler, compile, erase, RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    Functor.map_map, Prod.map_def, id_eq] using observed

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every supported collected current program has an actual current native execution with the same reply and entire projected physical state. Private original root receipts add no runtime read capability. -/
theorem supported_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp Low A) (before : NativeState × P) (book : Book) (trace : Trace)
    (result : A × (RootState × Trace))
    (supported : result ∈ support
      ((simulateQ (handler configuration created credential) (simulateQ (compile (n := n) (source := source) (E := E) setup checks) work)).run
        ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace))) :
    ∃ actual, actual ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential) work).run before) ∧
      actual.1 = result.1 ∧ RegistrationNativePlatformPublicAdapterArchivalKemNative.project actual.2 = erase result.2 := by
  have reached : (result.1, erase result.2) ∈ support
      (Prod.map id erase <$>
        ((simulateQ (handler configuration created credential) (simulateQ (compile (n := n) (source := source) (E := E) setup checks) work)).run
          ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace))) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [program_source configuration created credential correct] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  exact ⟨actual, called, congrArg Prod.fst same, congrArg Prod.snd same⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.supported_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.supported_source
