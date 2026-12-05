-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootHop
/-! The original physical initial game retains its byte decision and the tag of its actual captured challenged token root. Erasure preserves the original startup, public inputs and prepared client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The tag is taken from the challenged token root in the actual captured pre-Build view. -/
def dispatchTag (before : StateGI RootT source KemSK) : Option Message :=
  (capturedRoot before).bind Prod.snd

/-- The original preparation and adversary run retain the complete tagged initial and Word states. -/
noncomputable def initialTaggedFinal (previous : P) (ready : Ready) (target : Session) (bit : Bool) :
    OracleComp RootSpec (Value × (StateGI RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK))) :=
  initialPreparedRun setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
    budget.create target.2 target.1.val ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
    (some target.2.val) bit (adversary ready.initial.public)
    (RegistrationNativeKemServerState.project ready.initial.state, previous)

/-- The exact original byte decision and captured dispatch tag are read from one returned full run. -/
noncomputable def initialTagged (previous : P) (ready : Ready) (target : Session) (bit winning : Bool) :
    OracleComp RootSpec (Bool × Option Message) :=
  (fun result => (byteDecision setup.source canonical budget target winning (guess ready.initial.public) bit
    result.1 (projCI Prod.fst result.2.1), dispatchTag result.2.1)) <$>
    initialTaggedFinal configuration budget adversary previous ready target bit

/-- The prepared-root original initial game uses the same publication-dependent adversary and guess. -/
noncomputable def initialLiteralRoot (previous : P) (ready : Ready) (target : Session) (bit winning : Bool) :
    OracleComp RootSpec Bool :=
  initialLiteralRootAt setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
    ready.initial.created ready.initial.credential budget target bit (adversary ready.initial.public)
    (RegistrationNativeKemServerState.project ready.initial.state, previous) winning (guess ready.initial.public)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Forgetting only the dispatch tag is the exact original prepared-root initial game. -/
theorem tag_erase_initial (previous : P) (ready : Ready) (target : Session) (bit winning : Bool) :
    Prod.fst <$> initialTagged configuration budget adversary guess previous ready target bit winning =
      initialLiteralRoot configuration budget adversary guess previous ready target bit winning := by
  unfold initialTagged initialTaggedFinal initialLiteralRoot
  rw [Functor.map_map]
  exact prepared_decision_erase setup checks _ ready.initial.created ready.initial.credential budget target bit
    (adversary ready.initial.public) (RegistrationNativeKemServerState.project ready.initial.state, previous)
    winning (guess ready.initial.public)

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- The original generic indexedOf is reused verbatim over the same physical startup and tagged client. -/
noncomputable def initialIndexed (previous : P) (target : Session) (bit winning : Bool) :
    ProbComp (Bool × Option (Fin (budget.accept + budget.finish))) :=
  RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf (n := n) configuration identityIndex identifier rng budget previous
    (fun ready selected win => initialTagged (n := n) configuration budget adversary guess previous ready selected bit win) target winning

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Boolean erasure keeps the same physical sample, original None branch and publication-dependent initial client. -/
theorem initial_erase (previous : P) (target : Session) (bit winning : Bool) :
    Prod.fst <$> initialIndexed (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit winning =
      RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootUniform (n := n) configuration identityIndex identifier rng previous
        budget adversary guess target bit winning := by
  unfold initialIndexed RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_erase]
  unfold RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootUniform
  apply bind_congr
  intro packet
  cases found : packet.val.1.ready with
  | none => simp only [Option.map_none]
  | some ready =>
    simp only [Option.map_some]
    rw [tag_erase_initial]
    rfl

open Classical in
/-- Restrict the exact indexed initial outcome to the requested original root-family coordinate. -/
noncomputable def initialRootPart (previous : P) (target : Session) (bit : Bool)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool :=
  (fun result => result.1 && decide (result.2 = some index)) <$>
    initialIndexed (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit winning

#guard_full_output_values dispatchTag includes [capturedRoot]
#guard_full_output_values initialTaggedFinal includes [initialPreparedRun]
#guard_full_output_values initialTagged includes [byteDecision, dispatchTag]
#guard_full_output_values tag_erase_initial includes [prepared_decision_erase]
#guard_full_output_values initialIndexed includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf]
#guard_full_output_values initial_erase includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_erase, tag_erase_initial]
#guard_full_output_values initialRootPart includes [initialIndexed]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.dispatchTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.dispatchTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTaggedFinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTaggedFinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialTagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialLiteralRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialLiteralRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.tag_erase_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.tag_erase_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialIndexed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialIndexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialRootPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialRootPart
