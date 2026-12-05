-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompatErasure
/-! No-read initial-payload clients preserve the original initialized source profile for every terminal observer. Constructor failure, private challenge data, Rust outcome and persistent platform state are retained exactly. -/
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

variable [AdapterServerConstructorPrimitive.Standard]

/-- Every observer of the original physical output has the identical initialized no-read profile. -/
theorem no_read_profile (identityIndex : Nat) (identifier : U64) (rng : R) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (decision : RegistrationNativeExperiment.Public →
      (RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK ×
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
          (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))) → Bool) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.productionProfile configuration
      identityIndex identifier rng bit
      (fun publication => simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
        (adversary publication))
      (fun publication output => decision publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
            (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)))) =
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile configuration
      identityIndex identifier rng bit adversary decision := by
  funext previous
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.productionProfile,
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile]
  refine bind_congr fun packet => ?_
  cases packet.val.1.ready with
  | none => rfl
  | some ready =>
    simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome,
      RegistrationNativePlatformPublicAdapterTraceLift.eraseStore,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial] using
      congrArg (fun action : ProbComp (RustM (A × Objects R) ×
          (RegistrationNativePlatformSdkReification.Backend n KemSK ×
            RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
              (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))) =>
        (fun output => (decision ready.initial.public output, output.2.2.1.1)) <$> action)
        (no_read_run configuration ready.initial.created bit (adversary ready.initial.public)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready previous))

/-- The experiment-owned uniform hidden bit preserves exact no-read compatibility for every original observer. -/
theorem no_read_sampled_profile (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (decision : RegistrationNativeExperiment.Public → Bool →
      (RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK ×
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R
          (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))) → Bool) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sampledProductionProfile configuration
      identityIndex identifier rng
      (fun publication => simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
        (adversary publication))
      (fun publication bit output => decision publication bit
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
            (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)))) =
    RegistrationNativePlatformPublicAdapterInitialPayloadExecution.sampledProfile configuration
      identityIndex identifier rng adversary decision := by
  funext previous
  exact bind_congr fun bit => congrFun
    (no_read_profile configuration identityIndex identifier rng bit adversary
      (fun publication output => decision publication bit output)) previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_profile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_sampled_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_read_sampled_profile
