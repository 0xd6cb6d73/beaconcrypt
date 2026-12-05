-- SPDX-License-Identifier: 0BSD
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot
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
/-- A selected producer's own actual supported Accept starts in the unused-getter phase and takes the exposed route. -/
theorem selected_origin (selectedAccept : Nat) (entry : Entry)
    (good : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good (n := n)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept entry)
    (chosen : entry.ordinal = selectedAccept) :
    ∃ (packet : registration.InitPacket) (before after : ((ModelState × Receipt) × Obs) × List Entry),
      before.1.1.1.1.2.1.2 = none ∧ before.1.1.1.1.1.1.parsedAccepts = selectedAccept ∧
      (.ok (some entry.binding.handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate true)
        (.inr (.accept packet))).run before) ∧ after.2 = before.2 ++ [entry] := by
  obtain ⟨exposure, raw, packet, before, after, parsed, ordinal, route, window, called, appended⟩ := good
  have selected : before.1.1.1.1.1.1.parsedAccepts = selectedAccept := ordinal.symm.trans chosen
  have unused : before.1.1.1.1.2.1.2 = none := window (by omega)
  have isExposed : exposure = true := by simpa [chosen] using route
  rw [isExposed] at called
  exact ⟨packet, before, after, unused, selected, called, appended⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual covered Server snapshot is associated with a specific producer entry carrying its own same-call Window. -/
theorem snapshot_producer (selectedAccept : Nat)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (entries : List Entry) (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source))
    (good : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept entries)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.SnapshotsCovered memo entries snapshots)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source) (present : snapshot ∈ snapshots)
    (info : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.RootInfo)
    (origin : snapshot.origin = some info) (server : info.kind = .server) :
    ∃ entry ∈ entries, info.session = some entry.binding.handle ∧ info.root.bytes = memo.roots entry.binding.root.key ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good (n := n)
        configuration created credential selected pairs publicKey challenge candidate selectedAccept entry := by
  obtain ⟨entry, member, sameHandle, sameRoot⟩ := covered snapshot present info origin server
  exact ⟨entry, member, sameHandle, sameRoot, good entry member⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.selected_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.selected_origin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.snapshot_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.snapshot_producer
