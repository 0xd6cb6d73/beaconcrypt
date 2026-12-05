-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot
/-! A selected fresh root query can be answered by a fixed root in the literal client and Word stack. The unpinned stack is exactly the original uniform-root game. The private provenance index partitions that game's true event without changing its original root-query budget. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run)
section Literal
/-- Root cache plus the number of fresh root messages answered so far. -/
abbrev RootCache := RootOracle.QueryCache × Nat

/-- Coins pass through; a cached message is answered from the cache; the `index`-th fresh message gets `pinned`;
every other fresh message gets a fresh uniform root (as `uniformImpl`). -/
noncomputable def pinImpl (index : Nat) (pinned : RootOutput) : QueryImpl RootSpec (StateT RootCache ProbComp)
  | .inl coin => StateT.mk fun s => (fun u => (u, s)) <$> unifSpec.query coin
  | .inr message => StateT.mk fun s => match s.1 message with
    | some root => pure (root, s)
    | none => if s.2 = index then pure (pinned, (s.1.cacheQuery message pinned, s.2 + 1))
      else do
        let root ← $ᵗ RootOutput
        pure (root, (s.1.cacheQuery message root, s.2 + 1))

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
variable {Value : Type}
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
variable (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (native : RegistrationNativeKemServerState.State n source × P)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential

/-- The literal stopped client ledger of `liveTemplate`. -/
noncomputable abbrev ledger :=
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger (n := n) (KemSK := KemSK) setup.source.crypto created credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target) (some target.2.val)
    publication.serverKeyId bounds

/-- The literal Word service of the F-WP19 root client over the actual ambient. -/
noncomputable abbrev word :=
  RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient target.2.val prepared.pairs
    prepared.publicKey prepared.challenge target.1.val

/-- Step 1: the byte interpreter at the adversary boundary, with the `index`-th fresh root pinned to `w`. -/
noncomputable def implB (index : Nat) (w : RootOutput) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (ClientState n source KemSK × WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × RootCache) ProbComp) :=
  stack (ledger (setup := setup) created credential budget target publication bounds)
    (stack (word configuration created credential budget target prepared) (pinImpl index w))

/-- The same stack over the unpinned uniform root oracle of `uniformGame`. -/
noncomputable def implU :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (ClientState n source KemSK × WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × RootOracle.QueryCache) ProbComp) :=
  stack (ledger (setup := setup) created credential budget target publication bounds)
    (stack (word configuration created credential budget target prepared) PqxdhCorrelatedExpandHybrid.uniformImpl)

/-- The literal decision of `liveTemplate`, read from the final flattened state. -/
noncomputable def decision {σw : Type} (z : Value × (ClientState n source KemSK × σw)) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision setup.source budget filter guess target winning
    (z.1, z.2.1.ledger) z.2.1

/-- The literal initial state: empty client, cold Word state of the opening native state, empty root cache. -/
noncomputable def initial (cache : Type) (empty : cache) :
    ClientState n source KemSK × WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × cache :=
  (ClientState.initial, RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, empty)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Step 1 rewriting (source equation, no premise): the F-WP19 uniform-root game is the KEM preparation followed by the
flattened byte stack over the uniform root oracle, with the literal decision read from the final state. -/
theorem uniform_stack :
    RegistrationNativePlatformPublicAdapterLiveFsKemExecution.uniformRootAt configuration created credential budget filter guess
        target winning publication bounds adversary native =
      (do
        let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
        (fun z => decision (setup := setup) budget filter guess target winning z) <$>
          (simulateQ (implU configuration created credential budget target publication bounds prepared)
            (adversary publication)).run (initial native RootOracle.QueryCache ∅)) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemExecution.uniformRootAt PqxdhCorrelatedExpandHybrid.uniformGame
    RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootClient
    RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client
    RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client
    RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins,
    bind_map_left, map_bind]
  congr 1
  funext prepared
  simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp, pure_bind]
  rw [stack_run, stack_run, Functor.map_map, Functor.map_map]
  rfl

end Literal

/-- If every supported outcome on which the event holds carries a private index, the event mass is the sum of its index-restricted masses. -/
theorem index_split {X : Type} {N : Nat} (prior : ProbComp X) (event : X → Bool) (index : X → Option (Fin N))
    (cover : ∀ x ∈ support prior, event x = true → (index x).isSome) :
    𝒟[event <$> prior] {true} =
      ∑ i : Fin N, 𝒟[(fun x => event x && decide (index x = some i)) <$> prior] {true} := by
  apply RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_map
  intro x supported
  by_cases holds : event x = true
  · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (cover x supported holds)
    simp [holds, hj]
  · simp [holds]

section Actual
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source

/-- One part of the actual uniform game selected by its private fresh-query provenance index. -/
noncomputable def rootPart (σ : Session) (i : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool :=
  (fun point => point.1 && decide (point.2 = some i)) <$>
    RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed (n := n) configuration identityIndex identifier rng
      bounds adversary budget filter guess previous σ winning

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original true-event probability is exactly the finite sum of the private-index parts. -/
theorem root_split (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (σ : Session) (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng
      bounds adversary budget filter guess previous σ winning] {true} =
      ∑ i : Fin (budget.accept + budget.finish),
        𝒟[rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ i winning] {true} := by
  have split := index_split
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed (n := n) configuration identityIndex identifier rng
      bounds adversary budget filter guess previous σ winning) Prod.fst Prod.snd
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover configuration objects ensureInit serverEd identityIndex identifier rng
      bounds adversary budget filter guess previous qRead bounded σ winning)
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase] at split
  exact split
end Actual
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.implB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.implB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.implU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.implU

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.uniform_stack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.uniform_stack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.index_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.index_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.root_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.root_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.implB includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.uniform_stack includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.root_split includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.index_split,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover]
