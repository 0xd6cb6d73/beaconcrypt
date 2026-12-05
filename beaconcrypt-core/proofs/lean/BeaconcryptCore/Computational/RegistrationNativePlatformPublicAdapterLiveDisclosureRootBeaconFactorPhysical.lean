-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSource
/-! The actual privately collected root-aware Beacon factor retains its complete source result, environment and first-record Stage tape jointly under projection to the original Native/platform/KEM implementation. Only private root collection, the root Book and the separately accounted uniform analysis counter are projected. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical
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
/-- Removing only actual private collection and the honest root Book preserves the whole arbitrary root-aware computation on its same ordinary backend. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RootSpec A) (before : Backend) (book : Book) (trace : Trace) :
    (fun result => (result.1, result.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation) work).run ((before, book), trace) =
        (simulateQ ordinary (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup) work)).run before := by
  have retained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.program_erase rootImplementation work ((before, book), trace)
  have projected := congrArg (Functor.map (Prod.map id Prod.fst)) retained
  simp only [Functor.map_map, Prod.map, id_eq] at projected
  exact projected.trans (RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real ordinary setup correct work (before, book))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual adaptive native trusted program retains its complete Native/platform/KEM state and full reply under the existing indexed-KEM source compiler. -/
theorem native_program (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A) (before : Native × P) :
    (simulateQ ordinary (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (simulateQ RegistrationNativeKemBeaconCompiler.trusted work))).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project <$>
        (RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
          (simulateQ (RegistrationNativeExperiment.trusted setup checks configuration.agreement.representation created source) work))).run before := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation
  rw [RegistrationNativePlatformPublicAdapterArchivalKemNative.project, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  have changed := congrArg (Functor.map (fun result => (result.1, ((result.2.1, before.2), result.2.2))))
    (RegistrationNativeKemBeaconCompiler.trusted_program setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) checks
      RegistrationNativePlatformPublicAdapterRouting.route source.verify configuration.agreement.representation created work before.1)
  simpa only [RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformExperiment.liftNative,
    RegistrationNativePlatformMldsaProgram.lift_coins, StateT.run, StateT.lift, bind_pure_comp,
    map_apply, Functor.map_map, RegistrationNativePlatformPublicAdapterArchivalKemNative.project,
    RegistrationNativeKemAcceptCompiler.nativeProject, Prod.map, id_eq] using changed.symm

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal collected Beacon Finish factor keeps its full result, mutable environment and exact first-record Stage tape jointly with the actual projected Native/platform/KEM poststate. -/
theorem body (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (wire : RegistrationNativeWire.Wire) (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary × List Log)
    (before : Native × P) (book : Book) (trace : Trace) :
    (fun result => (result.1, result.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body (n := n) (E := E) setup wire note pending packet owner oneTime).run environment)).run
          ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project <$>
        (RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
          (simulateQ (RegistrationNativeExperiment.trusted setup checks configuration.agreement.representation created source)
            ((RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body (n := n) setup wire note pending packet owner oneTime).run environment)))).run before := by
  rw [program configuration created credential correct,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorReal.body setup wire note pending packet owner oneTime environment]
  exact native_program configuration created credential _ before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.native_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorPhysical.body
