-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient
/-! The actual masked source Build and root-model callback retain the exact same producer ciphertext in their successful response. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (State)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource (restore output)
variable {n : Nat} {P E R Error I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every successful actual baseOther Build serializes the pre-consumption producer ciphertext under the same private renderer. -/
theorem baseOther_build_ciphertext
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (front : State) (world : RegistrationServerRootCompiler.Local n)
    (client : RegistrationNativeKemServerState.State n source) (platform : P)
    (handle : Nat) (application : Option (Slice U8))
    (serverEq : client.server = restore memo.roots front world)
    (history : List RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered history front)
    (assigned : U64) (encoded : alloc.vec.Vec U8) (after : RegistrationNativeKemServerState.State n source) (finalPlatform : P)
    (supported : (.ok (some (assigned, encoded)), (after, finalPlatform)) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
      (.inr (.build handle application))).run (client, platform))) :
    ∃ binding ∈ history, binding.handle = handle ∧
      RegistrationNativeResponseCiphertext.EncodedFrom RegistrationNativePlatformConcreteSource.wire.encodeResponse
        binding.accepted.pending.kem_ciphertext (TranscriptAuthParts.absSlice encoded) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    StateT.run, serverEq, support_map, Set.mem_image] at supported
  obtain ⟨⟨⟨nativeReply, nativeServer⟩, nextPlatform⟩, called, same⟩ := supported
  change ((nativeReply, nativeServer), nextPlatform) ∈ support (((fun result => (result.1,
      RegistrationNativeKemServerState.mask {client with server := result.2})) <$>
    ((RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.erased configuration.reservePeer (RegistrationNativeMldsa.owned source credential)
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) handle application).run (restore memo.roots front world))).run platform) at called
  rw [StateT.run_map, support_map, Set.mem_image] at called
  obtain ⟨⟨⟨underReply, nativeServer⟩, underPlatform⟩, actualCall, actualEq⟩ := called
  simp only [Prod.mk.injEq] at same actualEq
  have success : underReply = .ok (some (assigned, encoded)) := actualEq.1.1.trans same.1
  subst underReply
  obtain ⟨token, row, written⟩ := source_build_ciphertext
    RegistrationNativePlatformMldsaProgram.coins setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.erased configuration.reservePeer (RegistrationNativeMldsa.owned source credential)
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    configuration.reservePackets handle application assigned encoded (restore memo.roots front world) nativeServer platform underPlatform actualCall
  obtain ⟨binding, present, handleEq, ciphertextEq⟩ := restored_token_ciphertext memo.roots
    (fun _ : Unit => world) front history covered handle token row
  exact ⟨binding, present, handleEq, ciphertextEq ▸ written⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual root-model Build uses the same covered producer's ciphertext under its reached private renderer. -/
theorem model_build_ciphertext {World : Type}
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (history : List RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered history store)
    (handle : Nat) (application : Option (Slice U8))
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace))
    (serverEq : before.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render store)
    (assigned : U64) (encoded : alloc.vec.Vec U8)
    (supported : (.ok (some (assigned, encoded)), after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      (.inl (.inr (.build handle application)))).run before)) :
    ∃ binding ∈ history, binding.handle = handle ∧
      RegistrationNativeResponseCiphertext.EncodedFrom RegistrationNativePlatformConcreteSource.wire.encodeResponse
        binding.accepted.pending.kem_ciphertext (TranscriptAuthParts.absSlice encoded) := by
  let front : State := ⟨store.control, store.pin, store.consumed, store.sessions, ()⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
    support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  obtain ⟨⟨actualReply, ⟨native, actualPlatform⟩⟩, leaf, eq⟩ := called
  subst actual
  cases same
  exact baseOther_build_ciphertext configuration created credential before.2.1 front (render store.world)
    before.1.1.1 before.1.1.2 handle application serverEq history covered assigned encoded native actualPlatform leaf

#guard_full_output_values baseOther_build_ciphertext includes [source_build_ciphertext, restored_token_ciphertext,
  RegistrationNativePlatformSourceSeal.build]
#guard_full_output_values model_build_ciphertext includes [baseOther_build_ciphertext]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.baseOther_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.baseOther_build_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.model_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.model_build_ciphertext
