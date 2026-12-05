-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource
/-! The exact Stage observation of a physically interpreted root-aware Beacon factor is the literal current Native first-record sample. Every underlying source effect remains in the original computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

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




variable {Auxiliary Log : Type}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace (Backend × Book)
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "ordinary" => RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation (n := n) configuration created credential
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual collected source factor and current native factor have the same complete first-record Stage sample, with no supplied run or root correspondence. -/
theorem body (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (pending : registration.BeaconPending) (packet : Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before : Native) (previous : P) (past : List Log) (book : Book) (trace : Trace) :
    (fun result => result.1.2.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body (n := n) (E := E) setup wire note pending
          (RegistrationNativePlatformExtractedSdkFinish.decodedPacket packet) owner oneTime).run
            (RegistrationWorldAgreementCompiler.erase before.server.world, past))).run
              ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project (before, previous), book), trace) =
      Prod.snd <$> RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire note
        RegistrationNativePlatformMldsaProgram.coins checks configuration.agreement.representation created
          pending packet owner oneTime before previous past := by
  have actual := congrArg (Functor.map (fun result => result.1.2.2))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.body configuration created credential correct
      wire note pending (RegistrationNativePlatformExtractedSdkFinish.decodedPacket packet) owner oneTime
        (RegistrationWorldAgreementCompiler.erase before.server.world, past) (before, previous) book trace)
  simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample,
    RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformExperiment.liftNative,
    StateT.run, StateT.run_map, Prod.map_def, id_eq] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical.body
