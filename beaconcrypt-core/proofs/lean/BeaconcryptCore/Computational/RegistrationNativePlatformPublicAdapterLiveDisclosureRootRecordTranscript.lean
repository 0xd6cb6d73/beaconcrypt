-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource
/-! Literal original record-profile public entries retain original Finish outputs and their exact source opening/closing counts. This tape has no I private-application projection and carries no private root/snapshot object. Generic known-candidate normalization can consume these actual public buffers and separately emitted read receipts. The mathematical source tape may contain a selected read which a saved unknown-key client must stop before emitting. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (Spec)
structure Entry (source : RegistrationNativeMldsa.Source) (KemSK : Type) (mode : PqxdhDeploymentInterface.Mode) where
  query : (Spec (source := source) (KemSK := KemSK) mode).Domain
  reply : (Spec (source := source) (KemSK := KemSK) mode).Range query

structure Receipt (source : RegistrationNativeMldsa.Source) (KemSK : Type) (mode : PqxdhDeploymentInterface.Mode) where
  opened : Nat
  closed : Nat
  entry : Entry source KemSK mode

abbrev State (mode : PqxdhDeploymentInterface.Mode) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential × List (Receipt source KemSK mode)

noncomputable def clock (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential) : Nat :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical configuration created credential before).backend.2.1.2).position

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
noncomputable def handler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode) (StateT (State (n := n) configuration created credential mode) ProbComp) :=
  fun query before => (fun result => (result.1, result.2, before.2 ++
    [⟨clock configuration created credential before.1, clock configuration created credential result.2, ⟨query, result.1⟩⟩])) <$>
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds mode query).run before.1

/-- Public receipt logging preserves the exact current ordinary source callback, complete private root/test state and original mode reply. -/
theorem query_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain) (before : State (n := n) configuration created credential mode) :
    Prod.map id Prod.fst <$> (handler configuration created credential correct serverKid bounds mode query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds mode query).run before.1 := by
  simp only [handler, StateT.run, Functor.map_map]
  exact id_map _

/-- The entire ordinary multi-test/read profile retains identical original observations and randomness after erasing only its exact public receipt tape. -/
theorem program_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A) (before : State (n := n) configuration created credential mode) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential correct serverKid bounds mode) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds mode) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase configuration created credential correct serverKid bounds mode) work before

/-- Each receipt contains only the literal public query/reply and same-run actual source-prefix counts. Finish bytes use the original mode interface. -/
theorem query_receipt (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain)
    (before after : State (n := n) configuration created credential mode) (reply : (Spec (source := source) (KemSK := KemSK) mode).Range query)
    (supported : (reply, after) ∈ support ((handler configuration created credential correct serverKid bounds mode query).run before)) :
    (reply, after.1) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds mode query).run before.1) ∧
      after.2 = before.2 ++ [⟨clock configuration created credential before.1, clock configuration created credential after.1, ⟨query, reply⟩⟩] := by
  simp only [handler, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact ⟨called, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.query_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.query_receipt
