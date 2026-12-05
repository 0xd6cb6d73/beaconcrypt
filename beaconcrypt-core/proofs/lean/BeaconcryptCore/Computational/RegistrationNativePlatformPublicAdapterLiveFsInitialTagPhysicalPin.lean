-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagPin
/-! The original physical startup retains refusal and the exact preparation-first eager pinned client. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsRootSplit (restrictIndex)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (cold)
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)

/-- Same prepared keys, then one eager root, then the actual initial tagged pinned stack. -/
noncomputable def initialPinnedReady (previous : P) (ready : Ready) (target : Session) (bit : Bool)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool := do
  let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
  let root ← $ᵗ RootOutput
  (fun result => restrictIndex index
    ((byteDecision setup.source canonical budget target winning (guess ready.initial.public) bit result.1
      (projCI Prod.fst result.2.1), dispatchTag result.2.1), labels result.2.2.1.1.2.2)) <$>
    (simulateQ (initialPinnedStack setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
      target.2.val target.1.val ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
      (some target.2.val) bit prepared index.val root) (adversary ready.initial.public)).run
      (initialClientGI, ((cold (RegistrationNativeKemServerState.project ready.initial.state, previous), fun _ => none), (∅, 0)))

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Original physical startup refusal is retained before the preparation-first pinned client. -/
noncomputable def initialPinnedPart (previous : P) (target : Session) (bit : Bool)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool := do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure false
  | some ready => initialPinnedReady configuration budget adversary guess previous ready target bit index winning

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Exact initial root restriction equals the actual eager pinned experiment, without loss. -/
theorem initial_root_pin (previous : P) (target : Session) (bit : Bool)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning =ᵈ
      initialPinnedPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning := by
  unfold initialRootPart initialIndexed RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedGame initialPinnedPart
  rw [map_bind]
  apply EvalDistEq.bind_right
  intro packet
  cases found : packet.val.1.ready with
  | none => simp only [found, Option.map_none, map_pure, Bool.false_and]; rfl
  | some ready =>
    simp only [found, Option.map_some]
    unfold initialTagged initialTaggedFinal initialPinnedReady
    exact initial_prepared_pin setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential) target.1.val ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
      (some target.2.val) bit (adversary ready.initial.public)
      (RegistrationNativeKemServerState.project ready.initial.state, previous) index budget.create target.2 _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same no-loss equality preserves the exact probability of true. -/
theorem initial_root_pin_true (previous : P) (target : Session) (bit : Bool)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    Pr{let value ← initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning}[value = true] =
      Pr{let value ← initialPinnedPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning}[value = true] := by
  exact (initial_root_pin (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning).prEvent_eq (fun value => value = true)
#guard_full_output_values initialPinnedReady includes [RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare, initialPinnedStack, byteDecision, dispatchTag]
#guard_full_output_values initialPinnedPart includes [RegistrationNativePlatformPublicAdapterInitializationPhysical.sample, initialPinnedReady]
#guard_full_output_values initial_root_pin includes [initial_prepared_pin]
#guard_full_output_values initial_root_pin_true includes [initial_root_pin]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedReady' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initialPinnedPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_root_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_root_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_root_pin_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_root_pin_true
