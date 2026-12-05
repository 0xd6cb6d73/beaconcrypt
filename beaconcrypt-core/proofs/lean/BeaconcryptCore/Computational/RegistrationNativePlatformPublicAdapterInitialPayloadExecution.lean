-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedDispatcher
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
/-! The initialized initial-payload sibling executes the literal current mandatory-ML public dispatcher. Its generic private-application trace and handlers are defined in InitialPayloadRuntime. This module supplies no confidentiality bound or proved honest-target event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects M)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
section Configured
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
/-- The configured source pilot executes the original logged public-adapter Build body. -/
theorem configured_selectedBuild_run (created :PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R (P×RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (selectedBuild (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit session left right) before =
      (fun result=>(result.1,result.2.1,result.2.2,
        dispatch session left right bit (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2)) <$>
        RegistrationNativePlatformPublicAdapterSourceRuntime.run
          (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
            (.inl (.inr (.build session (some (if bit then right else left))))))
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  selectedBuild_run _ _ _ _ _ _

variable [AdapterServerConstructorPrimitive.Standard]

noncomputable def initial (world :PqxdhRecordLiftWorld.State n)
    (ready :AdapterServerConstructorInitialized.Ready n KemSK R source) (previous :P) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R (P×RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)) :=
  let stored:=RegistrationNativePlatformPublicAdapterInitializationPhysical.initialStore world ready previous
  {stored with backend:=(stored.backend.1,((stored.backend.2,[]),{}))}

/-- Actual source startup, mandatory ML configuration, source objects, RNG, shared cache and persistent platform are retained. -/
noncomputable def profile (identityIndex :Nat) (identifier :U64) (rng :R) (bit :Bool)
    (adversary :RegistrationNativeExperiment.Public→OracleComp Spec A)
    (decision :RegistrationNativeExperiment.Public→
      (RustM (A×Objects R)×(RegistrationNativePlatformSdkReification.Backend n KemSK×Platform R (P×RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)))→Bool) :
    StateT P ProbComp Bool :=fun previous=>do
  let packet←RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n:=n) setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none=>pure (false,previous)
  | some ready=>
    (fun output=>(decision ready.initial.public output,output.2.2.1.1)) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (interpreter (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created) bit)
          (adversary ready.initial.public))
        (initial packet.val.2 ready previous)

/-- The hidden choice is an experiment-owned uniform bit, separate from caller RNG state. Only the private terminal decision receives it. -/
noncomputable def sampledProfile (identityIndex :Nat) (identifier :U64) (rng :R)
    (adversary :RegistrationNativeExperiment.Public→OracleComp Spec A)
    (decision :RegistrationNativeExperiment.Public→Bool→
      (RustM (A×Objects R)×(RegistrationNativePlatformSdkReification.Backend n KemSK×
        Platform R (P×RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)))→Bool) :
    StateT P ProbComp Bool :=fun previous=>do
  let bit←$ᵗ Bool
  profile configuration identityIndex identifier rng bit adversary (fun publication output=>decision publication bit output) previous

end Configured
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution.configured_selectedBuild_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution.configured_selectedBuild_run
