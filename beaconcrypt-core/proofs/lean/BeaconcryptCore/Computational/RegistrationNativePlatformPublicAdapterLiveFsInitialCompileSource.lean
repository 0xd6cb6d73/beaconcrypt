-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRouting
/-! The initial compiler's source foundation preserves the exact original physical output and private dispatch timing through the accepted joined model. Its selected Build is the literal source callback. The existing observed indexed service routes any eventual concrete initial template without changing its result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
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

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Forward projection retains the complete original clocked physical source state. -/
noncomputable def physical (before : Knowledge) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical configuration created credential
    (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential before)

/-- The actual joined production client has the exact literal initial/read/dispatch-clock source execution. -/
theorem source_program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) A) (before : Knowledge) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
        configuration created credential correct serverKid bounds bit)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production
          (source := source) (KemSK := KemSK)) work)).run before =
    run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter
      configuration created bit) work) (physical configuration created credential before) := by
  simpa only [Functor.map_map, Prod.map_def, id_eq, physical] using
    (congrArg (fun action => (fun result => embed (result.1,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical configuration created credential result.2)) <$> action)
      (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_program
        configuration created credential correct serverKid bounds bit work before)).trans
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program
        configuration created credential bit work
        (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock configuration created credential before))

/-- The challenged operand and pre-Build private receipt are the original configured selected Build callback. -/
theorem selected_build (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
        (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))) :
    run (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.selectedBuild
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit session left right) before =
    (fun result => (result.1, result.2.1, result.2.2,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch session left right bit
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2)) <$>
      run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build session (some (if bit then right else left))))))
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadExecution.configured_selectedBuild_run
    configuration created bit session left right before

local notation "RootState" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend
  (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every concrete observed initial template routes through the existing actual root and private KEM services. -/
theorem root_side_program (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
      (n := n) (source := source) (KemSK := KemSK)) A) (before : RootState × Collector) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation) work).run before =
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.implementation setup ambient
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project before.1) :=
  RegistrationNativePlatformPublicAdapterLiveFsKemExecution.source_routed configuration created credential selectedAccept work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.physical
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selected_build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.root_side_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.root_side_program
