-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalizeRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalizeTrace
/-! The actual private collector commutes with pool-transcript projection, including every stored before/callback-start backend. Root replies, callback clocks and the complete persistent Book remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
  (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
local notation "actualRoot" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential extractImpl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual collector forwarding and metadata capture preserve full optional replies after exactly the stated private projection. -/
theorem collector_query (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler actualRoot query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (projectedRoot configuration created credential extractImpl) query).run (normalizeSide before) := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
    normalizeSide, StateT.run, Functor.map_map, Prod.map_def, id_eq, record_normalize] using
    congrArg (Functor.map (fun result => (result.1, (result.2,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record query result.1
        (normalizeRoot before.1) (normalizeTrace before.2)))))
      (root_query configuration created credential extractImpl query before.1)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Arbitrary adaptive collected programs retain the exact complete reply and projected snapshot state. -/
theorem collector_program {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler actualRoot) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
        (projectedRoot configuration created credential extractImpl)) work).run (normalizeSide before) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ normalizeSide
    (collector_query configuration created credential extractImpl) work before


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual low callback keeps its projected opening and every saved root receipt at the same position. -/
theorem collector_low (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks actualRoot query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks
        (projectedRoot configuration created credential extractImpl) query).run (normalizeSide before) := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low, StateT.run, normalizeSide, enter_normalize] using
    collector_program configuration created credential extractImpl
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)
      (before.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter query before.1 before.2)


#guard_full_output_values collector_query includes [root_query, record_normalize]
#guard_full_output_values collector_program includes [collector_query]
#guard_full_output_values collector_low includes [collector_program, enter_normalize]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.collector_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.collector_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.collector_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.collector_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.collector_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.collector_low
