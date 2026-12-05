-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel
/-! Configured source normality follows internally from the actual maintained SDK carrier and its per-query source laws. This does not change the generic wrapper's failure-observing semantics or map a later failure to a successful run. The existing explicit configured native-operation contracts determine this source specialization. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceNormal
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (State physical)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects run embed)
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


/-- Every supported configured adaptive source execution has the exact normal Rust reply supplied by its internally maintained source/native carrier. -/
theorem program_normal (bit :Bool) (work :OracleComp Spec A)
    (before :State (n:=n) configuration created credential)
    (result :RustM (A×Objects R)×(RegistrationNativePlatformSdkReification.Backend n KemSK×(P×Private R)))
    (supported :result∈support (run
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) bit) work)
      (physical configuration created credential before))) :
    ∃answer objects,result.1=.ok (answer,objects):=by
  rw [←RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.program
    configuration created credential bit work before,support_map] at supported
  obtain ⟨native,_,same⟩:=supported
  exact ⟨native.1,RegistrationNativePlatformPublicAdapterSourceRuntime.objects
    (physical configuration created credential native.2),congrArg Prod.fst same.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceNormal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceNormal.program_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceNormal.program_normal
