-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRootBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedHistory
/-! The literal stopped live template retains exact private reference alignment from actual startup. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView (viewSnapshot)

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (afterLow)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential


open RegistrationNativePlatformPublicAdapterLiveFsClientLowering (view)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)



variable {Value : Type}
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)


local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers [AdapterServerConstructorPrimitive.Standard] in
/-- A live token identifies its retained Binding and an actual chronological WordRead with the same exact descriptor. Repeated identical descriptors may have multiple such reads. -/
theorem slot_occurrence
    (current : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) current.2)
    (history : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered current.1.1.2.2 current.2)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered current.2.retained store)
    (handle : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : store.sessions[handle]? = some (some ready)) :
    ∃ binding ∈ current.2.retained, binding.handle = handle ∧
      ready = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted binding.root.original ∧
      ∃ index, ∃ bound : index < current.1.1.2.2.length,
        (current.1.1.2.2[index]).original = binding.root.original ∧
        (current.1.1.2.2[index]).word = binding.root.word := by
  obtain ⟨binding, recorded, sameHandle, sameReady⟩ := covered handle ready found
  have admitted := descriptors.2 binding recorded
  have captured := history.2 binding recorded admitted.2
  obtain ⟨index, bound, original, word⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_index current.1.1.2.2 binding.root captured
  exact ⟨binding, recorded, sameHandle, sameReady, admitted, index, bound, original, word⟩

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers [AdapterServerConstructorPrimitive.Standard] in
/-- Choose the first actual chronological WordRead with the Binding's exact request and symbolic Word. -/
theorem slot_first_occurrence
    (current : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) current.2)
    (history : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered current.1.1.2.2 current.2)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered current.2.retained store)
    (handle : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : store.sessions[handle]? = some (some ready)) :
    ∃ binding ∈ current.2.retained, binding.handle = handle ∧
      ready = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted binding.root.original ∧
      ∃ index, ∃ bound : index < current.1.1.2.2.length,
        (current.1.1.2.2[index]).original = binding.root.original ∧
        (current.1.1.2.2[index]).word = binding.root.word ∧
        ∀ earlier, ∀ earlierBound : earlier < current.1.1.2.2.length, earlier < index →
          (current.1.1.2.2[earlier]).original ≠ binding.root.original ∨
          (current.1.1.2.2[earlier]).word ≠ binding.root.word := by
  classical
  obtain ⟨binding, present, sameHandle, sameReady, admitted, index, bound, original, word⟩ :=
    slot_occurrence current store descriptors history covered handle ready found
  have existsIndex : ∃ index, ∃ bound : index < current.1.1.2.2.length,
      (current.1.1.2.2[index]).original = binding.root.original ∧ (current.1.1.2.2[index]).word = binding.root.word :=
    ⟨index, bound, original, word⟩
  let first := Nat.find existsIndex
  obtain ⟨firstBound, firstOriginal, firstWord⟩ := Nat.find_spec existsIndex
  refine ⟨binding, present, sameHandle, sameReady, admitted, first, firstBound, firstOriginal, firstWord, ?_⟩
  intro earlier earlierBound earlierFirst
  by_contra noDifference
  push Not at noDifference
  exact (Nat.find_min existsIndex earlierFirst) ⟨earlierBound, noDifference.1, noDifference.2⟩

include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal stopped live template preserves reference alignment from each actual successful startup. -/
theorem live_covered (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (provider : RegistrationNativeSecretWordKemProvider.State KemSK)
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (result : Bool × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        target.1.val pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query))
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
        ready.initial.created ready.initial.credential ready.initial.public bounds adversary)).run
      ((((RegistrationNativeKemServerState.project ready.initial.state, previous), (provider, [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩))) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac result.2 ∧
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered result.2.1.1.2.2 result.2.2 := by
  have aligned := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveHistory.live_aligned
    configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
    target winning packet ready returned pairs publicKey challenge candidate exposed provider cache roots result called
  refine ⟨aligned, ?_⟩
  let wordWork := simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (n := n) (source := source) (E := E) setup checks)
    (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
      ready.initial.created ready.initial.credential ready.initial.public bounds adversary)
  have reached : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        target.1.val pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed)) wordWork).run
      ((((RegistrationNativeKemServerState.project ready.initial.state, previous), (provider, [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩)) := by
    have composed : (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
          (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
          target.1.val pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
          (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
          target.1.val pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed) ∘ₛ
        RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks) := rfl
    rw [composed] at called
    simpa only [wordWork, ← QueryImpl.simulateQ_compose] using called
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage.program_covered setup
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
    target.1.val pairs publicKey challenge candidate exposed (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
    wordWork _ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.empty_covered []) result reached

include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal stopped live template preserves reference alignment from each actual successful startup. -/
theorem live_occurrences (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (provider : RegistrationNativeSecretWordKemProvider.State KemSK)
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (result : Bool × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        target.1.val pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query))
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
        ready.initial.created ready.initial.credential ready.initial.public bounds adversary)).run
      ((((RegistrationNativeKemServerState.project ready.initial.state, previous), (provider, [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩))) :
    ∃ (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
      (render : RegistrationServerRootCompiler.Local n → RegistrationServerRootCompiler.Local n),
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced result.2.1.2.1 store ∧
      result.2.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore result.2.1.2.1.roots render store ∧
      ∀ handle ready, store.sessions[handle]? = some (some ready) →
        ∃ binding ∈ result.2.2.retained, binding.handle = handle ∧
          ready = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding ∧
          RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted binding.root.original ∧
          ∃ index, ∃ bound : index < result.2.1.1.2.2.length,
            (result.2.1.1.2.2[index]).original = binding.root.original ∧
            (result.2.1.1.2.2[index]).word = binding.root.word := by
  have pair := live_covered configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
    target winning packet ready returned pairs publicKey challenge candidate exposed provider cache roots result called
  obtain ⟨⟨_, descriptors, store, render, covered, refs, native⟩, history⟩ := pair
  refine ⟨store, render, refs, native, ?_⟩
  intro handle session found
  exact slot_occurrence result.2 store descriptors history covered handle session found


include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every surviving actual live token has an admitted Binding and the first exact matching source-coordinate occurrence. -/
theorem live_first_occurrences (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (packet : Packet) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (exposed : Bool)
    (provider : RegistrationNativeSecretWordKemProvider.State KemSK)
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (result : Bool × (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        target.1.val pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query))
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate setup.source budget filter guess target winning
        ready.initial.created ready.initial.credential ready.initial.public bounds adversary)).run
      ((((RegistrationNativeKemServerState.project ready.initial.state, previous), (provider, [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, [])), ⟨none, none, []⟩))) :
    ∃ (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
      (render : RegistrationServerRootCompiler.Local n → RegistrationServerRootCompiler.Local n),
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced result.2.1.2.1 store ∧
      result.2.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore result.2.1.2.1.roots render store ∧
      ∀ handle ready, store.sessions[handle]? = some (some ready) →
        ∃ binding ∈ result.2.2.retained, binding.handle = handle ∧
          ready = RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding ∧
          RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted binding.root.original ∧
          ∃ index, ∃ bound : index < result.2.1.1.2.2.length,
            (result.2.1.1.2.2[index]).original = binding.root.original ∧
            (result.2.1.1.2.2[index]).word = binding.root.word ∧
            ∀ earlier, ∀ earlierBound : earlier < result.2.1.1.2.2.length, earlier < index →
              (result.2.1.1.2.2[earlier]).original ≠ binding.root.original ∨
              (result.2.1.1.2.2[earlier]).word ≠ binding.root.word := by
  have pair := live_covered configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
    target winning packet ready returned pairs publicKey challenge candidate exposed provider cache roots result called
  obtain ⟨⟨_, descriptors, store, render, covered, refs, native⟩, history⟩ := pair
  refine ⟨store, render, refs, native, ?_⟩
  intro handle session found
  exact slot_first_occurrence result.2 store descriptors history covered handle session found

#guard_full_output_values slot_first_occurrence includes [slot_occurrence]
#guard_full_output_values slot_occurrence includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_index]
#guard_full_output_values live_covered includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveHistory.live_aligned, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage.program_covered]
#guard_full_output_values live_first_occurrences includes [live_covered, slot_first_occurrence]
#guard_full_output_values live_occurrences includes [live_covered, slot_occurrence]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.slot_first_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.slot_first_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.slot_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.slot_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.live_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.live_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.live_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.live_occurrences


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.live_first_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence.live_first_occurrences
