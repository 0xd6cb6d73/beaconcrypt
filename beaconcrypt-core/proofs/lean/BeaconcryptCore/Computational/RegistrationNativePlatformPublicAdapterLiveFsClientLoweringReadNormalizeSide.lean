-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalizeCollector
/-! The genuine indexed service and an internally projected service have the exact same complete replies, private observations and projected source state, including adaptive future callbacks. No raw private pool transcript equality is asserted. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec liveRoot)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (side newObs)

noncomputable def projectedSide : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (StateT (SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) :=
  side setup checks (projectedRoot configuration created credential extractImpl)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every indexed operation preserves its full result and observations under the exact private pool-transcript projection. -/
theorem side_query (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$> (side setup checks actualRoot query).run before =
      (projectedSide configuration created credential extractImpl query).run (normalizeSide before) := by
  rcases query with ((⟨ordinal, low⟩ | other) | handle)
  case inl.inl =>
    simpa only [side, projectedSide, StateT.run, Functor.map_map, Prod.map_def, id_eq,
      normalizeSide, newObs_normalize] using
      congrArg (Functor.map (fun result => ((result.1,
        newObs (normalizeTrace before.2) result.2.2), result.2)))
        (collector_low configuration created credential extractImpl low before)
  case inl.inr =>
    simpa only [side, projectedSide, StateT.run, Functor.map_map, Prod.map_def, id_eq, normalizeSide] using
      congrArg (Functor.map (fun result => (result.1, (result.2, normalizeTrace before.2))))
        (root_program configuration created credential extractImpl
          (liveRoot (E := E) setup checks (.inl (.inr other))) before.1)
  case inr =>
    simpa only [side, projectedSide, StateT.run, Functor.map_map, Prod.map_def, id_eq, normalizeSide] using
      congrArg (Functor.map (fun result => (result.1, (result.2, normalizeTrace before.2))))
        (root_program configuration created credential extractImpl
          (liveRoot (E := E) setup checks (.inr handle)) before.1)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every adaptive indexed template keeps all replies and private observations while erasing only private pool transcript copies. -/
theorem side_program {Value : Type} (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : SideState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeSide <$> (simulateQ (side setup checks actualRoot) work).run before =
      (simulateQ (projectedSide configuration created credential extractImpl) work).run (normalizeSide before) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ normalizeSide
    (side_query configuration created credential extractImpl) work before

#guard_full_output_values projectedSide includes [side, projectedRoot]
#guard_full_output_values side_query includes [collector_low, newObs_normalize, root_program]
#guard_full_output_values side_program includes [side_query]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedSide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program
