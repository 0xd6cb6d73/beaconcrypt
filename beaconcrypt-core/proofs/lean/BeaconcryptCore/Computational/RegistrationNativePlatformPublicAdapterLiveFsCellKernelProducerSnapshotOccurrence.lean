-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordClientWindow
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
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


open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (PhaseWindow)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A covered Server snapshot selects its actual producer and the first admitted bounded root-query coordinate. -/
theorem snapshot_occurrence (selectedAccept : Nat)
    (current : (ModelState × Receipt) × List Entry)
    (client : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (good : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept current.2)
    (invariant : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup) client current)
    (cap : Nat) (historyBound : current.1.1.1.2.2.length ≤ cap)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source) (present : snapshot ∈ client.snapshots)
    (info : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.RootInfo)
    (origin : snapshot.origin = some info) (server : info.kind = .server) :
    ∃ entry ∈ current.2, info.session = some entry.binding.handle ∧ info.root.bytes = current.1.1.2.1.roots entry.binding.root.key ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good (n := n)
        configuration created credential selected pairs publicKey challenge candidate selectedAccept entry ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
      ∃ index, ∃ bound : index < current.1.1.1.2.2.length,
        (current.1.1.1.2.2[index]).original = entry.binding.root.original ∧
        (current.1.1.1.2.2[index]).word = entry.binding.root.word ∧ index < cap ∧
        (entry.binding.root.word = .atom → RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.ordinal
          (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original)
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels current.1.1.1.2.2) < cap) ∧
        ∀ earlier, ∀ earlierBound : earlier < current.1.1.1.2.2.length, earlier < index →
          (current.1.1.1.2.2[earlier]).original ≠ entry.binding.root.original ∨
          (current.1.1.1.2.2[earlier]).word ≠ entry.binding.root.word := by
  obtain ⟨entry, member, handle, root, entryGood⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.snapshot_producer
      configuration created credential selected pairs publicKey challenge candidate selectedAccept
      current.1.1.2.1 current.2 client.snapshots good invariant.2.2 snapshot present info origin server
  have occurrence := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first_bounded
    current.1.1.1.2.2 current.1.2 current.2 entry member invariant.1.2.2 invariant.1.1.2.1 invariant.1.2.1 cap historyBound
  exact ⟨entry, member, handle, root, entryGood, occurrence⟩

#guard_full_output_values snapshot_occurrence includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.snapshot_producer, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first_bounded]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence.snapshot_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotOccurrence.snapshot_occurrence
