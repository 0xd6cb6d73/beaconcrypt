-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighPreservation
/-! Actual source/root clock agreement and complete source-token authentication provenance are maintained through the full high interface and all test/fresh inner callbacks. The callback laws are established internally by the joined actual source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock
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
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential

noncomputable def Invariant (current : High) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential current.1

/-- Every full high query preserves root/source clock agreement and actual authentication provenance through all original inner callbacks. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighPreservation.query configuration created credential correct
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant configuration created credential correct)
    serverKid bounds bit selected before result prior supported

/-- The complete adaptive original high interface retains its same actual source callback clock and token-authentication table, including disclosure-dependent continuation choices. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighPreservation.program configuration created credential correct
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Invariant configuration created credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant configuration created credential correct)
    serverKid bounds bit work before result prior supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.program
