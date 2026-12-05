-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh
/-! The finite timed knowledge graph is generated internally from one actual high state: its public query/reply tape, exact historical reads, reached root snapshots, actual primitive request log, private KEM history and selected source lineage. The target selector/authority association and KEM encapsulation correctness transport remain separate obligations; this module supplies no cryptographic forward-secrecy bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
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


local notation "State" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness (Timed all earlier)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target known blocked)

noncomputable def actualPublic : RegistrationNativeExperiment.Public :=
  ⟨created.publicIdentity, credential.publicKey, created.server.server.metadata.sender⟩

noncomputable def facts (exposed : RegistrationNativeExperiment.Public) (current : State) : List (Timed (Value source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.startup exposed ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.history
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) current.2 ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.readFacts current.1.2.1.reads

noncomputable def rules (current : State) (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain) : List (Timed (Rule source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.rules setup created current.1.1.2.2.roots input ++
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.dhRules setup created
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential current.1.1).1.1.1.1 ++
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.kemRules
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential current.1.1).1.1.2 ++
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.publicRules setup created configuration.view
        current.1.1.2.2.roots
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential current.1.1).1.1.1.1
        current.1.1.1.2
        (all (facts configuration created credential (actualPublic created credential) current))).map (Timed.mk 0)

noncomputable def Fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh setup.source
    (rules configuration created credential current target.input) (facts configuration created credential exposed current) target current.1.2.1.reads

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The internally generated graph retains each actual private reached root recipe; original request bytes are rule premises and never given facts. -/
theorem root_present (current : State) (target : Target source)
    (hit : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.Hit (n := n) (source := source) (P := P) (KemSK := KemSK))
    (present : hit ∈ current.1.1.2.2.roots) :
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.wholeInput setup.source.crypto ⟨hit.request.input⟩⟩ : Timed _) ∈
      rules configuration created credential current target.input ∧
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components setup.source.crypto ⟨hit.request.input⟩⟩ : Timed _) ∈
      rules configuration created credential current target.input := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.root_present setup created
    current.1.1.2.2.roots hit present target.input
  exact ⟨List.mem_append_left _ actual.1, List.mem_append_left _ actual.2⟩

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers in
/-- A successful same-source retained token identifies the graph's actual functional root value, rather than an inverse lookup from equal bytes. -/
theorem receipt_root (accepted : agreement.ServerAgreement)
    (trace : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.RootState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
      (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted trace) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue setup.source.crypto ⟨receipt.root.request.input⟩ = accepted.root := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_value setup.source
    receipt.pending receipt.root.request receipt.requested receipt.read receipt.source
  rw [receipt.source.1] at actual
  exact actual.trans (congrArg ratchet.RatchetChain.mk receipt.installed)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Terminal material knowledge includes the complete internally generated source graph and all historical source reads, including nonaligned disclosed buffers. -/
theorem material_protected (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (fresh : Fresh configuration created credential exposed current target) (value : ratchet.RatchetChain)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Derivable (all (rules configuration created credential current target.input))
      (known (all (facts configuration created credential exposed current)) current.1.2.1.reads) (Value.bytes value) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.material_all setup.source
    (rules configuration created credential current target.input) (facts configuration created credential exposed current) target current.1.2.1.reads fresh value protectedValue

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Any literal known public or disclosed byte alias of protected material invalidates this internally generated freshness predicate. -/
theorem fact_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (value : ratchet.RatchetChain) (protectedValue : value ∈ blocked setup.source target) (ordinal : Nat)
    (reached : (⟨ordinal, Value.bytes value⟩ : Timed _) ∈ facts configuration created credential exposed current) :
    ¬ Fresh configuration created credential exposed current target := by
  intro fresh
  apply material_protected configuration created credential exposed current target fresh value protectedValue
  apply Derivable.given
  exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨ordinal, Value.bytes value⟩, reached, rfl⟩)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A historical actual read's nonaligned buffer alias remains compromising after the source field is removed. -/
theorem read_window_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (observed : RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)
    (present : observed ∈ current.1.2.1.reads) (bytes : Pqxdh.Bytes)
    (returned : bytes ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.readBytes observed.reply)
    (value : ratchet.RatchetChain) (sameValue : (Value.bytes value : Value source KemSK) ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.words bytes)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential exposed current target := by
  apply fact_not_fresh configuration created credential exposed current target value protectedValue observed.sourceOrdinal
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨observed, present, List.mem_map.mpr ⟨Value.bytes value,
    List.mem_flatMap.mpr ⟨bytes, returned, sameValue⟩, rfl⟩⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Exact public input buffers participate in the same alias check as later disclosure replies. -/
theorem input_window_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (observed : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.Receipt source KemSK)
    (present : observed ∈ current.2) (bytes : Pqxdh.Bytes)
    (given : bytes ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.inputs observed.entry.query)
    (value : ratchet.RatchetChain) (sameValue : (Value.bytes value : Value source KemSK) ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.fromBytes
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) bytes)
    (protectedValue : value ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential exposed current target := by
  apply fact_not_fresh configuration created credential exposed current target value protectedValue observed.opened
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨observed, present,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.input_present _ observed bytes given (Value.bytes value) sameValue⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.root_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.root_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.receipt_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.receipt_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.material_protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.material_protected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.fact_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.fact_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.read_window_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.read_window_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.input_window_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.input_window_not_fresh
