-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor
/-! The original initialized adaptive source execution derives the ordinary Server wire-sequence floor internally. The caller supplies its actual startup and execution observations, not a floor or cache certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Witness Direction)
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every actual initialized ordinary Server witness starts beyond registration cell zero and, when nonexhausted, uses wire sequence at least two. -/
theorem ordinary_server_floor (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (budget : Budget) (h : History source KemSK) (w : Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration ready.initial.created ready.initial.credential budget
      (result.1, result.2.1) result.2.2 h = some w)
    (direction : w.target.direction = .serverToBeacon) :
    1 ≤ w.target.depth.val ∧ ∃ snapshot origin current, result.2.2.2.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created ready.initial.credential
        snapshot = some (origin, current) ∧
      w.target.depth.val = current.refined.control.send_sequence.val ∧
      ∀ context : RawCtxSourceSend.SealContext, current.refined.control.send_sequence ≠ core.num.U64.MAX →
        ∃ pending, RawCtxSourceSend.beginSend current context = .SendKdfRequested pending ∧ 2 ≤ pending.sequence.val :=
  RegistrationNativePlatformPublicAdapterLiveFsWitnessFloor.serverToBeacon_floor
    configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
      bounds mode work result supported budget h w found direction

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.ordinary_server_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.ordinary_server_floor
