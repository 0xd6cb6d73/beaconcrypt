-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
/-- Clearing a one-use slot never reuses its allocation position. -/
theorem take_length (handle : Nat) {World : Type} (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2.sessions.length = before.sessions.length := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take
  split <;> simp


variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))


local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "observed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual Build consumes a slot before AD hashing, while preserving allocation positions on every outcome. -/
theorem build_length (handle : Nat) (application : Option (Slice U8))
    (before after : ModelState) (receipts : Receipt) (reply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac (before, receipts))
    (called : (reply, after) ∈ support ((modelService (.inl (.inr (.build handle application)))).run before)) :
    after.1.1.1.server.sessions.length = before.1.1.1.server.sessions.length := by
  obtain ⟨inv, desc, store, render, covered, refs, native⟩ := prior
  obtain ⟨next, sessions, nextRefs, server⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume.model_build_roster_consumed
      configuration created credential selected pairs publicKey challenge candidate exposed render store handle application
      before after native refs reply called
  dsimp only at native
  simpa only [server, native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
    List.length_map, sessions] using take_length handle store

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A refused, failed or divergent actual Accept allocates no position. -/
theorem accept_nohandle_length (packet : registration.InitPacket) (reply : RustM (Option Nat))
    (before after : ModelState × Receipt)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before)
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    after.1.1.1.1.server.sessions.length = before.1.1.1.1.server.sessions.length := by
  obtain ⟨inv, desc, store, render, covered, refs, native⟩ := prior
  obtain ⟨next, sessions, nextRefs, server⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptRefusal.typedAccept_nohandle
      configuration created credential selected pairs publicKey challenge candidate exposed packet reply before after
      render store inv refs native noHandle called
  simp only [server, native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
    List.length_map, sessions]

#guard_full_output_values build_length includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildConsume.model_build_roster_consumed, take_length]
#guard_full_output_values accept_nohandle_length includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptRefusal.typedAccept_nohandle]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.take_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.take_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.build_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.build_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.accept_nohandle_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptRoster.accept_nohandle_length
