-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagDecision
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootHopAt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileTemplate
/-! The projected initial execution is the original source client and byte decision, with the same prepared KEM sample and complete reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (stack_lower_base)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (cold)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open PqxdhKemIndCca
open ratchet (RatchetChain)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) {Value : Type}
variable (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (native : Native (n := n) (source := source) (P := P))
local notation "policy" => RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target
local notation "sourcePolicy" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy created credential target
local notation "sourceClient" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState (n := n) (source := source) (KemSK := KemSK)

/-- The literal initial source handler projects to the same complete no-bit client over any actual Word service. -/
theorem initial_literal_projection (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (before : sourceClient) (privateState : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (Prod.map projI id) <$>
      (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential sourcePolicy (some target.2.val) bit)
        (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge target.1.val)) work).run (before, privateState) =
      (simulateQ (stack (initialG lastFixed (some target.2.val) bit)
        (fun query => simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge target.1.val)
          (lower created credential policy query))) work).run (projI before, privateState) := by
  exact stack_lower_base _ (initialG lastFixed (some target.2.val) bit) (lower created credential policy) projI
    (fun query state => initial_source created credential target bit query state)
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge target.1.val)
    work before privateState

/-- The original source client retains its complete private result after the same preparation. -/
noncomputable def initialSourceRun : OracleComp PqxdhCorrelatedExpand.RootSpec
    (Value × (sourceClient × WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) := do
  let prepared ← PqxdhCorrelatedExpand.rootCoins
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
  (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential sourcePolicy (some target.2.val) bit)
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient target.2.val
      prepared.pairs prepared.publicKey prepared.challenge target.1.val)) work).run
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial, cold native)

/-- The same complete source run projects to the byte initial client, without a successful-source premise. -/
theorem prepared_source_projection :
    Prod.map id (Prod.map projI id) <$>
      initialSourceRun setup checks ambient created credential budget target bit work native =
      initialPreparedBytes setup checks ambient budget.create target.2 target.1.val created credential policy
        (some target.2.val) bit work native := by
  unfold initialSourceRun initialPreparedBytes
  rw [map_bind]
  apply bind_congr
  intro prepared
  exact initial_literal_projection setup checks ambient created credential budget target bit work target.2.val
    prepared.pairs prepared.publicKey prepared.challenge
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial (cold native)

/-- The literal prepared-root form is exactly the original F41 template at its original parsed target. -/
noncomputable def initialLiteralRootAt (winning : Bool) (guess : Value → Bool) :
    OracleComp PqxdhCorrelatedExpand.RootSpec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client setup checks ambient budget.create target.2 target.1.val native
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate setup.source budget target winning guess bit created credential work)

/-- Original template execution is the same full source run followed by its unchanged byte decision. -/
theorem source_run_decision (winning : Bool) (guess : Value → Bool) :
    (fun result => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision setup.source
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      budget target winning guess bit result.1 result.2.1) <$>
      initialSourceRun setup checks ambient created credential budget target bit work native =
      initialLiteralRootAt setup checks ambient created credential budget target bit work native winning guess := by
  unfold initialSourceRun initialLiteralRootAt
    RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client
    RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client
  simp only [PqxdhCorrelatedExpand.rootCoins, OracleComp.liftComp_pure, pure_bind, map_bind]
  apply bind_congr
  intro prepared
  have actual := stack_run
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential sourcePolicy (some target.2.val) bit)
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient target.2.val
      prepared.pairs prepared.publicKey prepared.challenge target.1.val)
    work RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial (cold native)
  have mapped := congrArg
    (Functor.map (fun result : (Value × sourceClient) × WordState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision setup.source
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        budget target winning guess bit result.1.1 result.1.2)) actual
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate, StateT.run'_eq,
    simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_pure_comp,
    simulateQ_map, StateT.run_map, Functor.map_map] using mapped.symm

/-- Tag erasure followed by the original byte decision is exactly the original prepared-root initial game. -/
theorem prepared_decision_erase (winning : Bool) (guess : Value → Bool) :
    (fun result => byteDecision setup.source
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      budget target winning guess bit result.1 (projCI Prod.fst result.2.1)) <$>
      initialPreparedRun setup checks ambient budget.create target.2 target.1.val created credential policy
        (some target.2.val) bit work native =
      initialLiteralRootAt setup checks ambient created credential budget target bit work native winning guess := by
  let decision : Value × (StateGI RatchetChain source KemSK × WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) → Bool :=
    fun result => byteDecision setup.source
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      budget target winning guess bit result.1 result.2.1
  have erase := congrArg (Functor.map decision)
    (prepared_run_erase setup checks ambient budget.create target.2 target.1.val created credential policy
      (some target.2.val) bit work native)
  have sourceEq := congrArg (Functor.map decision)
    (prepared_source_projection setup checks ambient created credential budget target bit work native)
  calc
    _ = decision <$> initialPreparedBytes setup checks ambient budget.create target.2 target.1.val created credential policy
          (some target.2.val) bit work native := by simpa only [Functor.map_map, decision, Prod.map, id_eq] using erase
    _ = (fun result => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision setup.source
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
          budget target winning guess bit result.1 result.2.1) <$>
          initialSourceRun setup checks ambient created credential budget target bit work native := by
      rw [← sourceEq]
      simp only [Functor.map_map, decision, Prod.map, id_eq, byte_decision_source]
    _ = _ := source_run_decision setup checks ambient created credential budget target bit work native winning guess

section Configured
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- With the original configured service this is precisely the accepted per-target uniform-root initial game. -/
theorem initial_literal_uniform (winning : Bool) (guess : Value → Bool) :
    PqxdhCorrelatedExpandHybrid.uniformGame
      (initialLiteralRootAt setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
        created credential budget target bit work native winning guess) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialUniformRootAt configuration created credential
        budget target winning guess bit work native := by
  rfl
end Configured

#guard_full_output_values initial_literal_projection includes [stack_lower_base, initial_source]
#guard_full_output_values prepared_source_projection includes [initial_literal_projection]
#guard_full_output_values initialLiteralRootAt includes [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate, RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client]
#guard_full_output_values source_run_decision includes [stack_run]
#guard_full_output_values prepared_decision_erase includes [prepared_run_erase, prepared_source_projection, byte_decision_source, source_run_decision]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_literal_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_literal_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialSourceRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialSourceRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_source_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_source_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialLiteralRootAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialLiteralRootAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.source_run_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.source_run_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_decision_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.prepared_decision_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_literal_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_literal_uniform
