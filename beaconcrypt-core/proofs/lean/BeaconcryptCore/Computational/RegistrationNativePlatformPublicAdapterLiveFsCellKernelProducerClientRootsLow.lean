-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow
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
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)



local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential selected pairs publicKey challenge candidate


/-- The exact current source roster, producer positions, client root table and captured snapshots agree. -/
def Invariant (client : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (state : WordState × List Entry) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) state ∧
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.TableCovered state.1.1.2.1 state.2 client.roots ∧
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.SnapshotsCovered state.1.1.2.1 state.2 client.snapshots

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal Get followed by Low preserves exact producer links through Build, Finish, snapshots and all failure replies. -/
theorem client_low_invariant (selectedAccept : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (prior : Invariant (setup := setup) clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow scope low).run clientBefore)).run before)) :
    Invariant (setup := setup) result.1.2 result.2 := by
  let opening := RegistrationNativeKemServerState.mask before.1.1.1.1.1
  let masked : ModelState := (((opening, before.1.1.1.1.2), before.1.1.1.2), before.1.1.2)
  let start : WordState × List Entry := ((masked, before.1.2), before.2)
  have getCalled : (opening, start) ∈ support ((selectedService selectedAccept (.inl (.inr (.inl ())))).run before) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source configuration created credential
      selected pairs publicKey challenge candidate selectedAccept before]
    simp [opening, start, masked]
  have getInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (.inl (.inr (.inl ()))) before (opening, start) prior.1 getCalled
  change result ∈ support ((simulateQ (selectedService selectedAccept) (do
    let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
    let outcome ← liftM ((RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).query
      (.inl (.inl (opening.parsedAccepts, low))))
    pure ((outcome.1, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow scope low outcome.1 outcome.2 opening clientBefore) :
      RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK))).run before) at called
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient] at called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source configuration created credential
    selected pairs publicKey challenge candidate selectedAccept before] at called
  simp only [pure_bind, mem_support_bind_iff, mem_support_pure_iff] at called
  obtain ⟨middle, lowCalled, same⟩ := called
  cases same
  have resultInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (.inl (.inl (opening.parsedAccepts, low))) start middle getInv lowCalled
  obtain ⟨inv, descriptors, store, render, covered, referenced, restored⟩ := getInv.1
  have localRoots := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.update_covered
    start.1.1.2.1 start.2 store render opening clientBefore.roots low middle.1.1 middle.1.2 prior.2.1
    (by simpa [getInv.2.2] using covered) restored
  have localSnapshots := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.note_covered
    start.1.1.2.1 start.2 scope low opening clientBefore prior.2.1 prior.2.2
  have advanced := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame.query_advance configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (.inl (.inl (opening.parsedAccepts, low))) start middle
    (RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate low middle.1.1 middle.1.2 opening clientBefore.roots)
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note scope low opening clientBefore)
    ⟨inv, descriptors, store, render, covered, referenced, restored⟩ getInv.2.1 getInv.2.2 localRoots localSnapshots lowCalled
  exact ⟨resultInv, advanced.1, advanced.2⟩

#guard_full_output_values client_low_invariant includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.update_covered, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots.note_covered, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame.query_advance, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.client_low_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.client_low_invariant
