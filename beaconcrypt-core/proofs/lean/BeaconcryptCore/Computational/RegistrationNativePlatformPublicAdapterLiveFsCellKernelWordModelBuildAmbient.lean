-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient
/-! The actual masked Build adapter retains the reference roster and complete platform execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient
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
/-- Every actual baseOther Build result restores a referenced roster and the actual reached World and platform. -/
theorem baseOther_build
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (front : State) (world : RegistrationServerRootCompiler.Local n)
    (client : RegistrationNativeKemServerState.State n source) (platform : P)
    (handle : Nat) (application : Option (Slice U8))
    (serverEq : client.server = restore memo.roots front world)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front)
    (reply : RustM (Option (U64 × alloc.vec.Vec U8))) (after : RegistrationNativeKemServerState.State n source) (finalPlatform : P)
    (supported : (reply, (after, finalPlatform)) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
      (.inr (.build handle application))).run (client, platform))) :
    ∃ nextFront nextWorld,
      after = RegistrationNativeKemServerState.mask {client with server := restore memo.roots nextFront nextWorld} ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo nextFront := by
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
  have native := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform.native_build_source
    RegistrationNativePlatformMldsaProgram.coins memo.roots memo setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.erased configuration.reservePeer (RegistrationNativeMldsa.owned source credential)
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) handle application front world prior platform
    ((underReply, nativeServer), underPlatform) actualCall
  obtain ⟨actual, _, restored, referenced⟩ := native
  simp only [Prod.mk.injEq] at same restored actualEq
  rcases same with ⟨replyEq, stateEq, platformEq⟩
  rcases restored with ⟨nativeEq, platformEq2⟩
  rcases actualEq with ⟨replyEq2, stateEq2, platformEq3⟩
  simp only [output, Prod.mk.injEq] at nativeEq
  rcases nativeEq with ⟨_, nativeServerEq⟩
  subst nativeServer
  subst after
  exact ⟨actual.1.1.2, actual.1.2, replyEq2.2.symm, referenced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual RootModel Build callback preserves its private root memo and a matching referenced native roster. -/
theorem model_build
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (front : State) (world : RegistrationServerRootCompiler.Local n) (handle : Nat) (application : Option (Slice U8))
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace))
    (serverEq : before.1.1.1.server = restore before.2.1.roots front world)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.2.1 front)
    (reply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      (.inl (.inr (.build handle application)))).run before)) :
    ∃ nextFront nextWorld,
      after.1.1.1 = RegistrationNativeKemServerState.mask {before.1.1.1 with server := restore before.2.1.roots nextFront nextWorld} ∧
      after.1.2 = before.1.2 ∧ after.2 = before.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.2.1 nextFront := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
    support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  obtain ⟨⟨actualReply, ⟨native, actualPlatform⟩⟩, leaf, eq⟩ := called
  subst actual
  cases same
  have result := baseOther_build configuration created credential before.2.1 front world before.1.1.1 before.1.1.2
    handle application serverEq prior actualReply native actualPlatform leaf
  obtain ⟨nextFront, nextWorld, restored, referenced⟩ := result
  exact ⟨nextFront, nextWorld, restored, rfl, rfl, referenced⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Build composes with the arbitrary private World renderer used by the retained-session invariant. -/
theorem model_build_roster {World : Type}
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (handle : Nat) (application : Option (Slice U8))
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace))
    (serverEq : before.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render store)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.2.1 store)
    (reply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      (.inl (.inr (.build handle application)))).run before)) :
    ∃ next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n),
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.2.1 next ∧
      after.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore after.2.1.roots
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal next := by
  let front : State := ⟨store.control, store.pin, store.consumed, store.sessions, ()⟩
  have initial : before.1.1.1.server = restore before.2.1.roots front (render store.world) := serverEq
  have valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.2.1 front := prior
  obtain ⟨nextFront, nextWorld, restored, _, sameMemo, referenced⟩ := model_build configuration created credential selected pairs publicKey challenge candidate exposed
    front (render store.world) handle application before after initial valid reply supported
  let next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n) :=
    ⟨nextFront.control, nextFront.pin, nextFront.consumed, nextFront.sessions, nextWorld⟩
  refine ⟨next, ?_, ?_⟩
  · rw [sameMemo]
    exact referenced
  · rw [sameMemo, restored]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient.baseOther_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient.baseOther_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient.model_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient.model_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient.model_build_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAmbient.model_build_roster
