-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource
/-! Exact native retain through the actual masked persistent ambient adapter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient
variable {n : Nat} {World P : Type} {source : RegistrationNativeMldsa.Source}

/-- Lifting the actual native retain callback through the same ambient server mask preserves the complete platform state and privately restored token roster. -/
theorem server_retain (coins : QueryImpl unifSpec (StateT P ProbComp))
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (client : RegistrationNativeKemServerState.State n source) (platform : P)
    (serverEq : client.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store)
    (value : roots binding.root.key = binding.accepted.root.bytes) :
    ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.server
      (RegistrationNativePlatformServerSdk.liftNative coins (RegistrationServerNativeSource.retain created binding.accepted))).run client).run platform =
    (fun actual => ((actual.1, RegistrationNativeKemServerState.mask {client with server := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render actual.2}), platform)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)).run store := by
  have native := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain roots render
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) store created
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer_native binding roots value] at native
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, RegistrationNativePlatformServerSdk.liftNative,
    StateT.run, serverEq]
  change _ = RegistrationServerNativeSource.retain created binding.accepted (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store) at native
  rw [← native]
  simp only [simulateQ_map]
  cases retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) store with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run, retained, simulateQ_pure] ; rfl
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run, retained, simulateQ_pure] ; rfl
  | ok result => rcases result with ⟨reply, next⟩; simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run, retained, simulateQ_pure] ; rfl


open BeaconcryptCore.Refinement

/-- Render the same private World through the adapter's actual persistent mask. -/
def maskLocal (localState : RegistrationServerRootCompiler.Local n) : RegistrationServerRootCompiler.Local n :=
  {localState with world := (RegistrationNativeKemWorldUniform.mask localState.world.1, localState.world.2)}

/-- Reapplying the same native mask leaves the renderer unchanged. -/
theorem maskLocal_idempotent (localState : RegistrationServerRootCompiler.Local n) :
    maskLocal (maskLocal localState) = maskLocal localState := by
  cases localState
  simp [maskLocal, RegistrationNativeKemWorldUniform.mask_idempotent]

/-- Masking a restored server is exactly restoration with the masked World renderer. -/
theorem mask_restore (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) :
    RegistrationNativeKemServerState.maskServer (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots (fun world => maskLocal (render world)) store := rfl

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {I KemSK E R Error : Type} {base : OracleSpec I}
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
/-- The literal live baseOther retain callback performs this same masked reference-store transition. -/
theorem baseOther_retain
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (client : RegistrationNativeKemServerState.State n source) (platform : P)
    (serverEq : client.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store)
    (value : roots binding.root.key = binding.accepted.root.bytes) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
      (.inr (.retain binding.accepted))).run (client, platform) =
    (fun actual => (actual.1, (RegistrationNativeKemServerState.mask {client with server := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render actual.2}, platform))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)).run store := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack, StateT.run]
  have actual := server_retain RegistrationNativePlatformMldsaProgram.coins binding roots render store created client platform serverEq value
  simp only [StateT.run] at actual
  rw [actual]
  simp only [Functor.map_map]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual RootModel retain leaf uses that same reference-store transition and keeps its Word history and private memo unchanged. -/
theorem model_retain
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace))
    (serverEq : before.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render store)
    (value : before.2.1.roots binding.root.key = binding.accepted.root.bytes) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      (.inl (.inr (.retain binding.accepted)))).run before =
    (fun actual => (actual.1, (((RegistrationNativeKemServerState.mask {before.1.1.1 with server := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render actual.2}, before.1.1.2), before.1.2), before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)).run store := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run]
  have actual := baseOther_retain configuration created credential binding before.2.1.roots render store before.1.1.1 before.1.1.2 serverEq value
  simp only [StateT.run] at actual
  rw [actual]
  simp only [Functor.map_map]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A supported actual model retain allocates the same symbolic handle and preserves all private model state. -/
theorem model_retain_supported
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)) (handle : Nat)
    (serverEq : before.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render store)
    (value : before.2.1.roots binding.root.key = binding.accepted.root.bytes)
    (supported : (.ok (some handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      (.inl (.inr (.retain binding.accepted)))).run before)) :
    ∃ next, (.ok (some handle), next) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)).run store) ∧
      after.1.1.1 = RegistrationNativeKemServerState.mask {before.1.1.1 with server := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render next} ∧
      after.1.1.2 = before.1.1.2 ∧ after.1.2 = before.1.2 ∧ after.2 = before.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference next handle = some binding.root.key := by
  rw [model_retain configuration created credential selected pairs publicKey challenge candidate exposed binding render store before serverEq value,
    support_map, Set.mem_image] at supported
  obtain ⟨⟨reply, next⟩, called, same⟩ := supported
  simp only [Prod.mk.injEq] at same
  obtain ⟨replyEq, stateEq⟩ := same
  subst reply
  subst after
  refine ⟨next, called, rfl, rfl, rfl, rfl, ?_⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run] at called
  cases retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) store with
  | fail error => simp [retained] at called
  | div => simp [retained] at called
  | ok result =>
    rcases result with ⟨answer, afterStore⟩
    simp only [retained, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq] at called
    obtain ⟨answerEq, storeEq⟩ := called
    subst answer
    subst afterStore
    exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) store next handle retained).2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem model_retain_restored
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)) (handle : Nat)
    (serverEq : before.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots render store)
    (value : before.2.1.roots binding.root.key = binding.accepted.root.bytes)
    (supported : (.ok (some handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
      (.inl (.inr (.retain binding.accepted)))).run before)) :
    ∃ next, (.ok (some handle), next) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)).run store) ∧
      after.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.2.1.roots (fun world => maskLocal (render world)) next ∧
      after.1.1.2 = before.1.1.2 ∧ after.1.2 = before.1.2 ∧ after.2 = before.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference next handle = some binding.root.key := by
  obtain ⟨next, called, state, platformEq, historyEq, cacheEq, ref⟩ := model_retain_supported configuration created credential
    selected pairs publicKey challenge candidate exposed binding render store before after handle serverEq value supported
  refine ⟨next, called, ?_, platformEq, historyEq, cacheEq, ref⟩
  rw [state]
  exact mask_restore before.2.1.roots render next

#guard_full_output_values model_retain_restored includes [model_retain_supported, mask_restore]
#guard_full_output_values model_retain_supported includes [model_retain, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference]
#guard_full_output_values model_retain includes [baseOther_retain]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther includes [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService]
#guard_full_output_values baseOther_retain includes [server_retain]
#guard_full_output_values server_retain includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer_native]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.server_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.server_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.baseOther_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.baseOther_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal_idempotent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.mask_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.mask_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain_restored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain_restored
