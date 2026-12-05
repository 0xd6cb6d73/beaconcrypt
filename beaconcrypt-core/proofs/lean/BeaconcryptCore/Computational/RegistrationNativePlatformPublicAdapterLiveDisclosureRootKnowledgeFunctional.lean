-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem
/-! The internally assembled graph includes the existing explicit functional KEM boundary, even when the adversary never invokes Finish/decapsulation. Optional shared values are dependency outputs, not given facts. This is a semantic source graph construction; executable selected-primitive transport and averaged recipient-family error bounds remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional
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
variable (exposed : RegistrationNativeExperiment.Public)

noncomputable def inventory (current : State) : List KemSK :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.inventory current.1.1.2.2.roots
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential current.1.1).1.1.2

noncomputable def rules (current : State) (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain) : List (Timed (Rule source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.rules configuration created credential current input ++
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipes setup.kem functional
      (inventory configuration created credential current)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.ciphertexts
        (all (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current)))).map (Timed.mk 0)

noncomputable def Fresh (current : State) (target : Target source) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh setup.source
    (rules configuration created credential functional exposed current target.input)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current)
    target current.1.2.1.reads

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An exact generated private key and known ciphertext supply the actual public functional algorithm edge, regardless of whether a protocol decapsulation has occurred. -/
theorem kem_present (current : State) (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain)
    (secret : KemSK) (stored : secret ∈ inventory configuration created credential current)
    (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext)
    (publicCiphertext : Value.ciphertext ciphertext ∈ all
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current))
    (shared : PqxdhKemIndCca.MlKemSharedSecret) (actual : functional.result secret ciphertext = some shared) :
    (⟨0, RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem secret ciphertext shared⟩ : Timed (Rule source KemSK)) ∈
      rules configuration created credential functional exposed current input := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨_, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.recipe_present setup.kem functional
    _ _ secret stored ciphertext
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeKem.ciphertext_present _ ciphertext publicCiphertext) shared actual, rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal disclosed SK knowledge together with the exact public ciphertext derives its functional shared value in this same actual-state graph. -/
theorem kem_derived (current : State) (input : RawCtxSourceChainHandles.Chain ratchet.RatchetChain)
    (secret : KemSK) (stored : secret ∈ inventory configuration created credential current)
    (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext)
    (publicCiphertext : Value.ciphertext ciphertext ∈ all
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current))
    (shared : PqxdhKemIndCca.MlKemSharedSecret) (actual : functional.result secret ciphertext = some shared)
    (disclosed : Value.kem secret ∈ known
      (all (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current)) current.1.2.1.reads) :
    Derivable (all (rules configuration created credential functional exposed current input))
      (known (all (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeGraph.facts configuration created credential exposed current)) current.1.2.1.reads)
      (Value.bytes ⟨PqxdhRootTableInitialization.rootArray shared⟩) := by
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.kem_derived secret ciphertext shared _ _ _ disclosed
    (List.mem_append_left _ publicCiphertext)
  exact List.mem_map.mpr ⟨_, kem_present configuration created credential functional exposed current input secret stored ciphertext publicCiphertext shared actual, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional.kem_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional.kem_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional.kem_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFunctional.kem_derived
