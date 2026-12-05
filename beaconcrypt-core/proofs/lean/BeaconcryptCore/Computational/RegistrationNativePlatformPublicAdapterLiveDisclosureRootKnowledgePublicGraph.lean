-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs
/-! The initialized initial-payload/live-disclosure envelope also retains finite public-key computations from actual inventoried or already known seed/scalar bytes, including public DH operands before publication. This additive private semantic graph grants no secret output as a fact and is not the executable recovery compiler or an alias/FS bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness (Timed all)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target known blocked)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)

noncomputable def facts (exposed : RegistrationNativeExperiment.Public) (current : State) : List (Timed (Value source KemSK)) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.constants (source := source) (KemSK := KemSK)).map (Timed.mk 0) ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current

noncomputable def secrets (exposed : RegistrationNativeExperiment.Public) (current : State) : List PqxdhJointIdentity.IdentitySeed :=
  let lower := current.1.1
  let actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential lower
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.inventory created configuration.view lower.2.2.roots actual.1.1.1.1 lower.1.2 ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.knownSecrets
      (all (facts configuration created credential exposed current))

noncomputable def points (exposed : RegistrationNativeExperiment.Public) (current : State) : List PqxdhJointIdentity.PeerEncoding :=
  let lower := current.1.1
  let actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential lower
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.operands lower.2.2.roots actual.1.1.1.1 ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.knownOperands
      (all (facts configuration created credential exposed current))

noncomputable def available (exposed : RegistrationNativeExperiment.Public) (current : State) : List (Value source KemSK) :=
  known (all (facts configuration created credential exposed current)) (current.1.2.1.reads)

noncomputable def rules (exposed : RegistrationNativeExperiment.Public) (current : State)
    (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain) : List (Timed (Rule source KemSK)) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.rules setup.source.crypto
    (available configuration created credential exposed current)).map (Timed.mk 0) ++
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional.rules configuration created credential functional exposed current input ++
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.recipes setup
      (secrets configuration created credential exposed current) (points configuration created credential exposed current)).map (Timed.mk 0))

noncomputable def Fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh setup.source
    (rules configuration created credential functional exposed current target.input)
    (facts configuration created credential exposed current)
    target (current.1.2.1.reads)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The internally generated actual source graph includes all three public-key edges for every inventoried/known seed; none of these outputs is a fact. -/
theorem public_present (exposed : RegistrationNativeExperiment.Public) (current : State)
    (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain) (seed : PqxdhJointIdentity.IdentitySeed)
    (present : seed ∈ secrets configuration created credential exposed current) :
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.edPublic setup seed⟩ : Timed _) ∈ rules configuration created credential functional exposed current input ∧
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.convertedPublic setup seed⟩ : Timed _) ∈ rules configuration created credential functional exposed current input ∧
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.scalarPublic setup seed⟩ : Timed _) ∈ rules configuration created credential functional exposed current input := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.present (source := source) setup _ seed present
  constructor
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_append_left _ actual.1, rfl⟩))
  constructor
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_append_left _ actual.2.1, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_append_left _ actual.2.2, rfl⟩))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal public or read192-byte buffers permit their own HKDF calculation, without restoring any erased original preimage. -/
theorem input_present (exposed : RegistrationNativeExperiment.Public) (current : State)
    (lineage : RawCtxSourceChainHandles.Chain ratchet.RatchetChain) (literal : pqxdh.RootKeyInput)
    (present : Value.input literal ∈ available configuration created credential exposed current) :
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.wholeInput setup.source.crypto literal⟩ : Timed _) ∈
      rules configuration created credential functional exposed current lineage := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.present setup.source.crypto _ literal present, rfl⟩)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Deriving any actual protected ancestor/key defeats material freshness in this larger source-generated graph, with all historical reads and both original-mode public tapes retained. -/
theorem derived_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (value : ratchet.RatchetChain) (protectedValue : value ∈ blocked setup.source target)
    (derived : Derivable (all (rules configuration created credential functional exposed current target.input))
      (known (all (facts configuration created credential exposed current))
        (current.1.2.1.reads)) (.bytes value)) :
    ¬ Fresh configuration created credential functional exposed current target := by
  intro fresh
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.material_all setup.source _ _ _ _ fresh value protectedValue derived

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- If HKDF of an actually known literal input reaches protected material, the strengthened event rejects the target. -/
theorem input_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (literal : pqxdh.RootKeyInput) (present : Value.input literal ∈ available configuration created credential exposed current)
    (protectedValue : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue setup.source.crypto literal ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential functional exposed current target := by
  apply derived_not_fresh configuration created credential functional exposed current target _ protectedValue
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeInputs.derived setup.source.crypto _ _ literal
  · exact List.mem_map.mpr ⟨_, input_present configuration created credential functional exposed current target.input literal present, rfl⟩
  · exact Derivable.given _ present

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A known source seed whose Ed public encoding aliases protected stream material is compromising even before that encoding is published. -/
theorem ed_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (seed : PqxdhJointIdentity.IdentitySeed) (present : seed ∈ secrets configuration created credential exposed current)
    (disclosed : Value.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.word seed) ∈
      known (all (facts configuration created credential exposed current))
        (current.1.2.1.reads))
    (protectedValue : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.word (setup.joint.publicKeys seed).ed25519 ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential functional exposed current target := by
  apply derived_not_fresh configuration created credential functional exposed current target _ protectedValue
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.ed_derived setup _ _ seed _ (Derivable.given _ disclosed)
  exact List.mem_map.mpr ⟨_, (public_present configuration created credential functional exposed current target.input seed present).1, rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same all-history material check includes the actual converted identity public key computed from a disclosed seed. -/
theorem converted_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (seed : PqxdhJointIdentity.IdentitySeed) (present : seed ∈ secrets configuration created credential exposed current)
    (disclosed : Value.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.word seed) ∈
      known (all (facts configuration created credential exposed current))
        (current.1.2.1.reads))
    (protectedValue : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.word (setup.joint.publicKeys seed).convertedX25519 ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential functional exposed current target := by
  apply derived_not_fresh configuration created credential functional exposed current target _ protectedValue
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.converted_derived setup _ _ seed _ (Derivable.given _ disclosed)
  exact List.mem_map.mpr ⟨_, (public_present configuration created credential functional exposed current target.input seed present).2.1, rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A known scalar computes its public point without waiting for the source ephemeral-publication callback; protected byte aliases are not separated by field role. -/
theorem scalar_not_fresh (exposed : RegistrationNativeExperiment.Public) (current : State) (target : Target source)
    (seed : PqxdhJointIdentity.IdentitySeed) (present : seed ∈ secrets configuration created credential exposed current)
    (disclosed : Value.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.word seed) ∈
      known (all (facts configuration created credential exposed current))
        (current.1.2.1.reads))
    (protectedValue : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.word (setup.dh.publicKey seed) ∈ blocked setup.source target) :
    ¬ Fresh configuration created credential functional exposed current target := by
  apply derived_not_fresh configuration created credential functional exposed current target _ protectedValue
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.scalar_derived setup _ _ seed _ (Derivable.given _ disclosed)
  exact List.mem_map.mpr ⟨_, (public_present configuration created credential functional exposed current target.input seed present).2.2, rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal public FF padding is known at ordinal zero in the initial graph as well, without a disclosure request. All original startup/public/read facts remain. -/
theorem ff_known (exposed : RegistrationNativeExperiment.Public) (current : State) :
    Value.bytes ⟨Std.Array.repeat 32#usize 255#u8⟩ ∈
      known (all (facts configuration created credential exposed current)) current.1.2.1.reads := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨⟨0, Value.bytes ⟨Std.Array.repeat 32#usize 255#u8⟩⟩,
    List.mem_append_left _ (List.mem_map.mpr ⟨_, RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts.ff_present, rfl⟩), rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.public_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.public_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.derived_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.derived_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.ed_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.ed_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.converted_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.converted_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.scalar_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.scalar_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.ff_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.ff_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.input_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.input_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.input_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublicGraph.input_not_fresh
