-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh
/-! The original ordinary record profile generates its finite timed semantic graph from the same actual root collector, retained native/pool values, exact original O/P public receipts and historical live reads. Public Finish bytes and both test alternatives participate; public constants are facts at ordinal zero. All root/primitive/lineage values remain rule dependencies, never facts merely because the private source reached them. This semantic graph is not the key-free saved observer or a final FS theorem; actual protected-test target/authority assignment and cryptographic recipe/alias distribution transport remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph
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


variable (mode : PqxdhDeploymentInterface.Mode)
local notation "State" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.State (n := n) configuration created credential mode
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness (Timed all)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target known blocked)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)

noncomputable def sourceBase (current : State) := current.1.2.1.1
noncomputable def reads (current : State) := current.1.2.1.2.1.reads
noncomputable def facts (exposed : RegistrationNativeExperiment.Public) (current : State) : List (Timed (Value source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.facts
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) exposed current.2
      (reads configuration created credential mode current)

noncomputable def rules (exposed : RegistrationNativeExperiment.Public) (current : State)
    (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain) : List (Timed (Rule source KemSK)) :=
  let lower := sourceBase configuration created credential mode current
  let actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential lower
  let inventory := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.inventory lower.2.2.roots actual.1.1.2
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.rules setup created lower.2.2.roots input ++
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.dhRules setup created actual.1.1.1.1 ++
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.kemRules actual.1.1.2 ++
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.publicRules setup created configuration.view
        lower.2.2.roots actual.1.1.1.1 lower.1.2
        (all (facts configuration created credential mode exposed current)) ++
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipes setup.kem functional inventory
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.ciphertexts
          (all (facts configuration created credential mode exposed current)))).map (Timed.mk 0)

noncomputable def Fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh setup.source
    (rules configuration created credential mode functional exposed current target.input)
    (facts configuration created credential mode exposed current) target (reads configuration created credential mode current)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every reached actual root retains its original whole-input and six-component recipes internally; original private preimages are required inputs, never leaked facts. -/
theorem root_present (exposed : RegistrationNativeExperiment.Public) (current : State)
    (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain)
    (hit : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.Hit (n := n) (source := source) (P := P) (KemSK := KemSK))
    (present : hit ∈ (sourceBase configuration created credential mode current).2.2.roots) :
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.wholeInput setup.source.crypto ⟨hit.request.input⟩⟩ : Timed _) ∈
      rules configuration created credential mode functional exposed current input ∧
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components setup.source.crypto ⟨hit.request.input⟩⟩ : Timed _) ∈
      rules configuration created credential mode functional exposed current input := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.root_present setup created
    (sourceBase configuration created credential mode current).2.2.roots hit present input
  exact ⟨List.mem_append_left _ actual.1, List.mem_append_left _ actual.2⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Material protection uses the internally generated graph and complete original-mode facts and historical reads, preserving all cross-field byte aliases. -/
theorem material_protected (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (fresh : Fresh configuration created credential mode functional exposed current target) (value : ratchet.RatchetChain)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Derivable (all (rules configuration created credential mode functional exposed current target.input))
      (known (all (facts configuration created credential mode exposed current)) (reads configuration created credential mode current)) (Value.bytes value) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.material_all setup.source
    (rules configuration created credential mode functional exposed current target.input) (facts configuration created credential mode exposed current)
      target (reads configuration created credential mode current) fresh value protectedValue

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An actual known public/disclosed alias of a protected ancestor or key defeats this semantic predicate, independent of which source field originally held those bytes. -/
theorem fact_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (value : ratchet.RatchetChain) (protectedValue : value ∈ blocked setup.source target) (ordinal : Nat)
    (reached : (⟨ordinal, Value.bytes value⟩ : Timed _) ∈ facts configuration created credential mode exposed current) :
    ¬ Fresh configuration created credential mode functional exposed current target := by
  intro fresh
  apply material_protected configuration created credential mode functional exposed current target fresh value protectedValue
  apply Derivable.given
  exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨ordinal, Value.bytes value⟩, reached, rfl⟩)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Original record-profile output buffers, including Finish application bytes and mode-O raw plaintext, invalidate freshness on every protected byte window they disclose. -/
theorem output_window_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (observed : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.Receipt source KemSK mode)
    (present : observed ∈ current.2) (bytes : Pqxdh.Bytes)
    (returned : bytes ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.outputs mode observed.entry.query observed.entry.reply)
    (value : ratchet.RatchetChain)
    (sameValue : (Value.bytes value : Value source KemSK) ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.fromBytes
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) bytes)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential mode functional exposed current target := by
  apply fact_not_fresh configuration created credential mode functional exposed current target value protectedValue observed.closed
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨observed, present,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.output_present _ observed bytes returned (Value.bytes value) sameValue⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every nonaligned window of a literal original public input, including both test alternatives, participates in the same cross-field material alias check. -/
theorem input_window_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (observed : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.Receipt source KemSK mode)
    (present : observed ∈ current.2) (bytes : Pqxdh.Bytes)
    (given : bytes ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRecordPublicBuffers.inputs mode observed.entry.query)
    (value : ratchet.RatchetChain)
    (sameValue : (Value.bytes value : Value source KemSK) ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.fromBytes
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) bytes)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential mode functional exposed current target := by
  apply fact_not_fresh configuration created credential mode functional exposed current target value protectedValue observed.opened
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨observed, present,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordFacts.input_present _ observed bytes given (Value.bytes value) sameValue⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Historical actual read windows remain compromising after their source fields have been erased or overwritten; owner, type and direction labels never separate equal byte values. -/
theorem read_window_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (observed : RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)
    (present : observed ∈ reads configuration created credential mode current) (bytes : Pqxdh.Bytes)
    (returned : bytes ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.readBytes observed.reply)
    (value : ratchet.RatchetChain)
    (sameValue : (Value.bytes value : Value source KemSK) ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.words bytes)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential mode functional exposed current target := by
  apply fact_not_fresh configuration created credential mode functional exposed current target value protectedValue observed.sourceOrdinal
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨observed, present, List.mem_map.mpr ⟨Value.bytes value,
    List.mem_flatMap.mpr ⟨bytes, returned, sameValue⟩, rfl⟩⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.root_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.root_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.material_protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.material_protected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.fact_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.fact_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.output_window_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.output_window_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.input_window_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.input_window_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.read_window_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordGraph.read_window_not_fresh
