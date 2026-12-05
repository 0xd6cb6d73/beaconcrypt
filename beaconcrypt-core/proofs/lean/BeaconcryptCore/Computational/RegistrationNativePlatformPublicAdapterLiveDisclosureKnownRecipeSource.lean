-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe
import BeaconcryptCore.Computational.PqxdhRootTableInitialization
/-! The finite known-input instruction interface has the original functional source interpretation. Its first/next/material projections use one and the same complete76-byte message-domain source response. The64-byte initializer is a prefix of the expansion at its own initialization-domain address. These are known-input functional equalities, not a hidden native/World joint-table coupling or a security bound; compiling actual known algorithm queries to the accepted primitive games still needs explicit bills. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value)
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe (Request Projection Spec)
open RawCtxSourceChainHandles (Chain chainOf materialOf)
variable {source : RegistrationNativeMldsa.Source} {I KemSK : Type} {base : OracleSpec I}

noncomputable def full (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (parent : RatchetChain) :
    RatchetChain × RatchetMaterial :=
  RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response crypto.crypto (RawCtxChainSend.nativeRequest parent))

noncomputable def result (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    Request source KemSK → Option (Value source KemSK)
  | .edPublic seed => some (.bytes ⟨PqxdhRootTableInitialization.rootArray
      (setup.joint.publicKeys (PqxdhPhase2GapDhSource.peer seed.bytes)).ed25519⟩)
  | .convertedPublic seed => some (.bytes ⟨PqxdhRootTableInitialization.rootArray
      (setup.joint.publicKeys (PqxdhPhase2GapDhSource.peer seed.bytes)).convertedX25519⟩)
  | .scalarPublic scalar => some (.bytes ⟨PqxdhRootTableInitialization.rootArray
      (setup.dh.publicKey (PqxdhPhase2GapDhSource.peer scalar.bytes))⟩)
  | .convertSeed seed => (PqxdhServerAuthExperiment.toWord32
      (setup.source.crypto.xsk (setup.secretOfSeed (PqxdhPhase2GapDhSource.peer seed.bytes)).toList)).map
        fun output => .bytes ⟨output⟩
  | .convertPublic input => match RegistrationPublicConversion.convert setup.source.crypto input.bytes with
      | .None => none | .Some output => some (.bytes ⟨output⟩)
  | .staticDh seed peer => (setup.joint.staticDh (PqxdhPhase2GapDhSource.peer seed.bytes)
      (PqxdhPhase2GapDhSource.peer peer.bytes)).map fun value => .bytes ⟨PqxdhRootTableInitialization.rootArray value⟩
  | .curveDh scalar peer => (setup.dh.dh (PqxdhPhase2GapDhSource.peer scalar.bytes)
      (PqxdhPhase2GapDhSource.peer peer.bytes)).map fun value => .bytes ⟨PqxdhRootTableInitialization.rootArray value⟩
  | .root input => some (.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue setup.source.crypto input))
  | .initial second parent => some (.bytes (chainOf setup.source id
      (if second then .initialSecond (.root parent) else .initialFirst (.root parent))))
  | .ratchet .first parent => some (.bytes ⟨(full setup.source parent).2.key.bytes⟩)
  | .ratchet .next parent => some (.bytes (full setup.source parent).1)
  | .ratchet .material parent => some (.material (full setup.source parent).2)
  | .decapsulate secret ciphertext => (functional.result secret ciphertext).map fun value =>
      .bytes ⟨PqxdhRootTableInitialization.rootArray value⟩

noncomputable def implementation (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) : QueryImpl (Spec source KemSK) Id :=
  fun request => pure (result setup functional request)

/-- Both initializer halves are computed from the same known parent using the actual initialization domain. -/
theorem initial (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (second : Bool) (parent : RatchetChain) :
    result (source := source) setup functional (.initial second parent) =
      some (.bytes (chainOf setup.source id
        (if second then .initialSecond (.root parent) else .initialFirst (.root parent)))) := rfl

/-- First32 uses the exact original full76 key coordinate, never an independent draw. -/
theorem first (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (parent : RatchetChain) :
    result (source := source) setup functional (.ratchet .first parent) =
      some (.bytes (chainOf setup.source id (.first (.root parent)))) := rfl

/-- The next-chain coordinate comes from that same complete source expansion. -/
theorem next (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (parent : RatchetChain) :
    result (source := source) setup functional (.ratchet .next parent) =
      some (.bytes (chainOf setup.source id (.next (.root parent)))) := rfl

/-- Full key/nonce material comes from the same source output, including the original nonce. -/
theorem material (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (parent : RatchetChain) :
    result (source := source) setup functional (.ratchet .material parent) =
      some (.material (materialOf setup.source id (.root parent))) := rfl

/-- Known whole-input reconstruction uses the original literal192-byte source input. -/
theorem root (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (input : pqxdh.RootKeyInput) :
    result (source := source) setup functional (.root input) =
      some (.bytes ⟨RegistrationAgreementShared.rootResponse setup.source.crypto ⟨input.bytes, pqxdh.PQXDH_INFO⟩⟩) := rfl

/-- The actual known-input initialization is the64-byte prefix of the longer stream at the same initialization-domain address. This alone does not establish a hidden table's joint distribution. -/
theorem initial_prefix (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput) :
    PqxdhRefinement.absBytes (PqxdhRootTableInitialization.initialResponse crypto.crypto
        ⟨PqxdhRootTableInitialization.rootArray root, ratchet.INITIAL_RATCHET_INFO⟩).bytes =
      (PqxdhJointKdf.streamBytes (PqxdhJointKdf.productionStream crypto.crypto
        (PqxdhJointKdf.initialAddress root.toList))).take 64 :=
  PqxdhRootTableInitialization.initialResponse_prefix crypto root

/-- Public Ed bytes are computed from the already known seed by the actual source public algorithm. -/
theorem ed_public (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (seed : RatchetChain) :
    result (source := source) setup functional (.edPublic seed) = some (.bytes
      ⟨PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys (PqxdhPhase2GapDhSource.peer seed.bytes)).ed25519⟩) := rfl

/-- The converted public bytes use that same known seed and original joint identity interface. -/
theorem converted_public (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (seed : RatchetChain) :
    result (source := source) setup functional (.convertedPublic seed) = some (.bytes
      ⟨PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys (PqxdhPhase2GapDhSource.peer seed.bytes)).convertedX25519⟩) := rfl

/-- Scalar public bytes are computed from the already known scalar by the actual source public algorithm. -/
theorem scalar_public (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (scalar : RatchetChain) :
    result (source := source) setup functional (.scalarPublic scalar) = some (.bytes
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey (PqxdhPhase2GapDhSource.peer scalar.bytes))⟩) := rfl

/-- Secret conversion executes the original source conversion on known seed material and preserves optional width rejection. -/
theorem convert_seed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (seed : RatchetChain) :
    result (source := source) setup functional (.convertSeed seed) =
      (PqxdhServerAuthExperiment.toWord32
        (setup.source.crypto.xsk (setup.secretOfSeed (PqxdhPhase2GapDhSource.peer seed.bytes)).toList)).map
          (fun output => .bytes ⟨output⟩) := rfl

/-- Reusing a known raw32 operand as a peer encoding changes no byte and requires no further primitive call. -/
theorem peer_roundtrip (input : RatchetChain) :
    PqxdhRootTableInitialization.rootArray (PqxdhPhase2GapDhSource.peer input.bytes) = input.bytes :=
  PqxdhPhase2InputBytes.word_roundtrip input.bytes

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.initial_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.ed_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.ed_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.converted_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.converted_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.scalar_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.scalar_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.convert_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.convert_seed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.peer_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.peer_roundtrip
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.initial
