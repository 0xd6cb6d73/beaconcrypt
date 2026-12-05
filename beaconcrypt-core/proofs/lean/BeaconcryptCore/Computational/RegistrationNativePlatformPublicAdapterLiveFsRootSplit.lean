-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplitStack
/-! The actual startup-averaged private root part has the distribution of the same tagged adversary stack with one fresh root sampled eagerly after KEM preparation. The index is read from source provenance and the final Word chronology. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun logged indexedClient indexedGame)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (tagged taggedFinal taggedRun RootT headTag)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndex (uniform_map)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG decisionG projC)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)
section Source
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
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

/-- The accepted actual source part, re-exported definitionally for root-split consumers. -/
noncomputable abbrev rootPart (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart (n := n) configuration identityIndex identifier rng
    bounds adversary budget filter guess previous σ index winning

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The accepted finite partition on the actual original source root game. -/
theorem root_split (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (σ : Session) (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng
      bounds adversary budget filter guess previous σ winning] {true} =
      ∑ index : Fin (budget.accept + budget.finish),
        𝒟[rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ index winning] {true} :=
  RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.root_split configuration objects ensureInit serverEd identityIndex identifier rng
    bounds adversary budget filter guess previous qRead bounded σ winning

/-- One ready startup packet's original private-index part, with the same tagged source client. -/
noncomputable def readyPart (ready : Ready) (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool :=
  restrictIndex index <$> uniformRun (logged (tagged (n := n) configuration bounds adversary budget filter guess previous ready σ winning))

/-- The original decision on the flattened tagged client state; root and Word cache coordinates are private. -/
noncomputable def decisionTagged (σ : Session) (winning : Bool)
    (point : Value × (StateG RootT source KemSK ×
      (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RootCache))) : Bool :=
  decisionG setup.source budget filter guess σ winning (point.1, point.2.1.ledger) (projC Prod.fst point.2.1)

/-- Pinned counterpart for one actual ready packet: actual preparation first, then one eager uniform root and the actual tagged stack. -/
noncomputable def pinnedReady (ready : Ready) (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool := do
  let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2
  let root ← $ᵗ PqxdhSecretInputKdf.RootOutput
  (fun point : Value × (StateG RootT source KemSK ×
      (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RootCache)) =>
    decisionTagged (n := n) (setup := setup) budget filter guess σ winning point &&
      decide (indexOf (budget.accept + budget.finish) point = some index)) <$>
    (simulateQ (taggedImplB setup checks (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n)
      configuration ready.initial.created ready.initial.credential) budget.create σ.2 σ.1.val
      ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
      setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val) prepared index.val root)
      (adversary ready.initial.public)).run
        (initialTagged (RegistrationNativeKemServerState.project ready.initial.state, previous))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Eager root pinning for each actual ready startup packet, with no extra source or budget premise. -/
theorem ready_pin (ready : Ready) (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    readyPart (n := n) configuration bounds adversary budget filter guess previous ready σ index winning =ᵈ
      pinnedReady (n := n) configuration bounds adversary budget filter guess previous ready σ index winning := by
  unfold readyPart tagged taggedFinal
  rw [uniform_tagged_part]
  unfold pinnedReady
  apply EvalDistEq.bind (EvalDistEq.refl _)
  intro prepared
  simpa only [restrictIndex, indexOf, decisionTagged] using
    (pinned_prepared_part setup checks (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n)
      configuration ready.initial.created ready.initial.credential) budget.create σ.2 σ.1.val
      ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
      setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val) (adversary ready.initial.public)
      (RegistrationNativeKemServerState.project ready.initial.state, previous) index
      (fun point => (decisionG setup.source budget filter guess σ winning (point.1, point.2.1.ledger)
        (projC Prod.fst point.2.1), headTag point.2.1)) prepared)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Startup averaging of the same ready-packet part is exactly the accepted original rootPart computation. -/
theorem rootPart_startup (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart (n := n) configuration identityIndex identifier rng
      bounds adversary budget filter guess previous σ index winning =
      (do
        let packet ← startup
        match packet.val.1.ready with
        | none => pure false
        | some ready => readyPart (n := n) configuration bounds adversary budget filter guess previous ready σ index winning) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart
    RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed
    RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf indexedGame
  rw [map_bind]
  apply bind_congr
  intro packet
  cases returned : packet.val.1.ready with
  | none =>
    simp only [returned, Option.map_none, map_pure]
    rfl
  | some ready =>
    simp only [returned, Option.map_some]
    simp only [readyPart, indexedClient, uniform_map, Functor.map_map]
    rfl

/-- The full actual pinned root part retains physical startup refusal and ready-packet source data. -/
noncomputable def pinnedPart (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool := do
  let packet ← startup
  match packet.val.1.ready with
  | none => pure false
  | some ready => pinnedReady (n := n) configuration bounds adversary budget filter guess previous ready σ index winning

/-- Distribution-level root pinning on the complete actual startup-averaged source part. -/
def RootPin (σ : Session) (winning : Bool) : Prop :=
  ∀ index : Fin (budget.accept + budget.finish),
    RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart (n := n) configuration identityIndex identifier rng
      bounds adversary budget filter guess previous σ index winning =ᵈ
      pinnedPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ index winning

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every private index part of the original source game admits the actual eager pinned tagged-stack representation. -/
theorem root_pin (σ : Session) (winning : Bool) :
    RootPin (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning := by
  intro index
  rw [rootPart_startup]
  unfold pinnedPart
  apply EvalDistEq.bind (EvalDistEq.refl _)
  intro packet
  cases packet.val.1.ready with
  | none => exact EvalDistEq.rfl
  | some ready => exact ready_pin configuration bounds adversary budget filter guess previous ready σ index winning
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact true-event equality consumed by the later join and probability hops. -/
theorem root_pin_true (σ : Session) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    𝒟[rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ index winning] {true} =
      𝒟[pinnedPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ index winning] {true} := by
  have distribution := root_pin (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning index
  exact congrArg (fun measure => measure {true}) distribution.evalDist_eq
end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit




















/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.readyPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.readyPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.decisionTagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.decisionTagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedReady' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.ready_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.ready_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart_startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart_startup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.RootPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.RootPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin_true

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.rootPart]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_split includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.root_split]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedPart includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.sample,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedReady]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinnedReady includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.decisionTagged]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.ready_pin includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_tagged_part,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.pinned_prepared_part]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart_startup,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.ready_pin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin_true includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin]
