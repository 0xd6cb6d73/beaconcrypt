-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildBinding
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSnapshotLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordClientWindow
/-! The successful selected Accept retains its reserved encapsulation ciphertext in the same producer receipt. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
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
/-- The same selected producer retains the reserved ciphertext when its own authenticated key is the selected key. -/
theorem selected_ciphertext (selectedAccept : Nat) (entry : Entry)
    (good : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good (n := n)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept entry)
    (chosen : entry.ordinal = selectedAccept)
    (matching : RegistrationRootInput.pqKey entry.binding.context.authenticated.registration.beacon_pq_public_key = publicKey) :
    entry.binding.accepted.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
  obtain ⟨packet, before, after, unused, ordinal, called, appended⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.selected_origin
      configuration created credential selected pairs publicKey challenge candidate selectedAccept entry good chosen
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have actualEq : actual = (.ok (some entry.binding.handle), after.1) := by
    have projected := congrArg (fun value => (value.1, value.2.1)) same
    simpa using projected.symm
  subst actual
  have erased : (.ok (some entry.binding.handle), after.1.1) ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) true))
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire (.inr (.accept packet)))).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate true (.inr (.accept packet)) before.1, support_map, Set.mem_image]
    exact ⟨(.ok (some entry.binding.handle), after.1), reached, rfl⟩
  have typed : (.ok (some entry.binding.handle), after.1.1) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) true))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before.1.1) := by
    simpa [RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler] using erased
  obtain ⟨binding, receipts, sameHandle, samePacket, atom⟩ :=
    typedAccept_ciphertext
      setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
      packet entry.binding.handle before.1.1 after.1.1 unused typed
  have stamps := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_single
    (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
    (fun state : (ModelState × Receipt) × Obs => state.1.2)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate true)
    (.inr (.accept packet)) before (.ok (some entry.binding.handle), after) binding called receipts
  have sameEntry : entry = ⟨binding, before.1.1.1.1.1.1.parsedAccepts⟩ := by
    simpa only [List.append_cancel_left_eq, List.cons.injEq, and_true] using appended.symm.trans stamps.2
  cases sameEntry
  exact atom matching

#guard_full_output_values selected_ciphertext includes [typedAccept_ciphertext,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedSnapshot.selected_origin,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_single]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.selected_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.selected_ciphertext
