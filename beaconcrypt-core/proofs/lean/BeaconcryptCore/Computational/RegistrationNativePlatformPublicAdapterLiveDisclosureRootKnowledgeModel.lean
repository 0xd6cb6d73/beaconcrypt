-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock
/-! Public facts and private root receipts are maintained beside the very same full high source execution. Only complete public operands and projected replies enter the public knowledge tape; all private source metadata remains available solely for internal dependency rules. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel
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


abbrev Base := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
abbrev State := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.State
  (Base (n := n) configuration created credential) source KemSK
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)

noncomputable def physical (before : State (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential before.1

noncomputable def clock (before : Base (n := n) configuration created credential) : Nat := before.1.2.2.position

noncomputable def handler (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT (State (n := n) configuration created credential) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit)
    (clock configuration created credential)

/-- The public fact receipt tape erases to the actual joined high source execution without changing a source callback, read or public result. -/
theorem program_erase (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler
        configuration created credential correct serverKid bounds bit) work).run before.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.program_erase _ _ work before

/-- The internally generated public-fact tape shares the literal source objects, complete low tape, legacy ledger and exact disclosure replies of the original high interface. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential result.2.1)) <$>
        (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceHandler configuration created serverKid bounds bit) work)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential before.1) := by
  have actual := congrArg (Functor.map (fun result => embed
    (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential result.2)))
      (program_erase configuration created credential correct serverKid bounds bit work before)
  simp only [Functor.map_map] at actual
  exact actual.trans (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_source
    configuration created credential correct serverKid bounds bit work before.1)

/-- The same actual run retains authentication provenance and the common source/root clock, without a caller-supplied callback correspondence. -/
theorem program_invariant (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.Invariant configuration created credential before.1)
    (supported : result ∈ support ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.Invariant configuration created credential result.2.1 := by
  have actual : (result.1, result.2.1) ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit) work).run before.1) := by
    rw [← program_erase configuration created credential correct serverKid bounds bit work before, support_map]
    exact Set.mem_image_of_mem _ supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighClock.program
    configuration created credential correct serverKid bounds bit work before.1 (result.1, result.2.1) prior actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_invariant
