-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
/-! The actual root service is oblivious to the private pool transcript. Ordinary queries inherit the existing native KEM source proof; honest root and public HMAC callbacks retain the same persistent Book and do not inspect that transcript. -/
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

noncomputable def projectedRoot : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
    (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT (RootState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) :=
  fun query before => Prod.map id normalizeRoot <$>
    (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation configuration created credential extractImpl query).run before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Exact complete root-service replies and persistent Book are retained after projecting only the pool transcript. -/
theorem root_query (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RootState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeRoot <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation configuration created credential extractImpl query).run before =
      (projectedRoot configuration created credential extractImpl query).run (normalizeRoot before) := by
  rcases query with ordinary | (request | publicQuery)
  case inl =>
    have same := RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_normalized
      configuration created credential ordinary before.1
    simpa only [projectedRoot, normalizeRoot, RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
      RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalized, StateT.run, Functor.map_map,
      Prod.map_def, id_eq, Function.comp_def] using
      congrArg (Functor.map (fun result => (result.1, (result.2, before.2)))) same
  all_goals simp only [projectedRoot, RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run, Functor.map_map,
    Prod.map_def, id_eq, normalizeRoot, RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Arbitrary adaptive actual root programs retain complete replies and the persistent Book under transcript projection. -/
theorem root_program {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFree.RootSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RootState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id normalizeRoot <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation configuration created credential extractImpl) work).run before =
      (simulateQ (projectedRoot configuration created credential extractImpl) work).run (normalizeRoot before) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ normalizeRoot
    (root_query configuration created credential extractImpl) work before

#guard_full_output_values projectedRoot includes [
  RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation, normalizeRoot]
#guard_full_output_values root_query includes [RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_normalized]
#guard_full_output_values root_program includes [root_query]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.projectedRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.root_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.root_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.root_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.root_program
