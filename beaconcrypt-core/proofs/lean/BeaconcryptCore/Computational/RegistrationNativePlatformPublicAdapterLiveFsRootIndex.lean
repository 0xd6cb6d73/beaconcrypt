-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom
/-! The actual live root game carries a private index chosen by the tested root's source provenance. Server and Beacon source coverage make every true decision carry a fresh-query ordinal below the original Accept plus Finish root-query cap. Forgetting that index returns the original root game exactly. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (literalRoot TagErase TagCover tagged taggedKind)

/-- Logging commutes with an output map without changing the same execution's root-query log. -/
theorem logged_map {A B : Type} (f : A → B) (client : OracleComp RootSpec A) :
    logged (f <$> client) = Prod.map f id <$> logged client := by
  unfold logged
  rw [simulateQ_map, StateT.run_map]
  rfl

/-- The actual uniform-root interpreter commutes with output mapping. -/
theorem uniform_map {A B : Type} (f : A → B) (client : OracleComp RootSpec A) :
    uniformRun (f <$> client) = f <$> uniformRun client := by
  unfold uniformRun
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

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

/-- The F-WP24a deliverable shape: startup-averaged uniform run of the index-instrumented tagged client. -/
noncomputable def indexedOf (tagged : Ready → Session → Bool → OracleComp RootSpec (Bool × Option Message))
    (σ : Session) (w : Bool) : ProbComp (Bool × Option (Fin (budget.accept + budget.finish))) :=
  indexedGame (budget.accept + budget.finish) startup (fun packet => packet.val.1.ready.map fun ready => tagged ready σ w)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem erase_of (tagged : Ready → Session → Bool → OracleComp RootSpec (Bool × Option Message))
    (tagErase : TagErase configuration bounds adversary budget filter guess previous tagged) (σ : Session) (w : Bool) :
    Prod.fst <$> indexedOf configuration identityIndex identifier rng budget previous tagged σ w =
      RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng
        bounds adversary budget filter guess previous σ w := by
  unfold indexedOf RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform
  rw [game_erase]
  apply bind_congr
  intro packet
  cases selected : packet.val.1.ready with
  | none => rfl
  | some ready =>
    simp only [Option.map_some]
    rw [tagErase ready σ w]
    rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem cover_of (tagged : Ready → Session → Bool → OracleComp RootSpec (Bool × Option Message))
    (tagErase : TagErase configuration bounds adversary budget filter guess previous tagged)
    (tagCover : TagCover configuration identityIndex identifier rng budget previous tagged) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (σ : Session) (w : Bool) :
    ∀ x ∈ support (indexedOf configuration identityIndex identifier rng budget previous tagged σ w), x.1 = true → x.2.isSome := by
  unfold indexedOf
  apply game_cover
  · intro packet _started client selected
    cases ready : packet.val.1.ready with
    | none => simp [ready] at selected
    | some value =>
      simp only [ready, Option.map_some, Option.some.injEq] at selected
      subst selected
      rw [tagErase value σ w]
      exact RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries configuration value.initial.created
        value.initial.credential budget filter guess σ w value.initial.public bounds adversary
        (RegistrationNativeKemServerState.project value.initial.state, previous) qRead (bounded value.initial.public)
  · intro packet started client selected
    cases ready : packet.val.1.ready with
    | none => simp [ready] at selected
    | some value =>
      simp only [ready, Option.map_some, Option.some.injEq] at selected
      subst selected
      exact tagCover packet started value ready σ w

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The two source obligations give exactly the `LiveFsCompilerReplanDraft.RootSplitFromIndexed` laws. -/
theorem root_split_laws (tagged : Ready → Session → Bool → OracleComp RootSpec (Bool × Option Message))
    (tagErase : TagErase configuration bounds adversary budget filter guess previous tagged)
    (tagCover : TagCover configuration identityIndex identifier rng budget previous tagged) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    (∀ σ w, Prod.fst <$> indexedOf configuration identityIndex identifier rng budget previous tagged σ w =
      RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng
        bounds adversary budget filter guess previous σ w) ∧
    ∀ σ w, ∀ x ∈ support (indexedOf configuration identityIndex identifier rng budget previous tagged σ w), x.1 = true → x.2.isSome :=
  ⟨erase_of configuration identityIndex identifier rng bounds adversary budget filter guess previous tagged tagErase,
   cover_of configuration identityIndex identifier rng bounds adversary budget filter guess previous tagged tagErase tagCover qRead bounded⟩

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual source decision has a logged tag in either possible head-origin case. -/
theorem tag_cover : TagCover (n := n) configuration identityIndex identifier rng budget previous
    (tagged (n := n) configuration bounds adversary budget filter guess previous) := by
  intro packet started ready returned σ winning point supported won
  have projected : uniformRun (logged (tagged (n := n) configuration bounds adversary budget filter guess previous ready σ winning)) =
      Prod.map Prod.fst id <$> uniformRun (logged (taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ winning)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_erase configuration bounds adversary budget filter guess previous ready σ winning,
      logged_map, uniform_map]
  rw [projected, support_map] at supported
  obtain ⟨kindPoint, kindSupported, rfl⟩ := supported
  have present := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.win_origin configuration identityIndex identifier rng
    bounds adversary budget filter guess previous packet started ready returned σ winning kindPoint kindSupported won
  cases kind : kindPoint.1.2 with
  | none => simp only [kind, Option.isSome_none, Bool.false_eq_true] at present
  | some origin =>
    cases origin with
    | server =>
      exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.server_cover configuration objects ensureInit serverEd
        identityIndex identifier rng bounds adversary budget filter guess previous packet started ready returned σ winning kindPoint kindSupported won kind
    | beacon =>
      exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.beacon_cover configuration objects ensureInit serverEd
        identityIndex identifier rng bounds adversary budget filter guess previous packet started ready returned σ winning kindPoint kindSupported won kind

/-- Startup-averaged private fresh-query index for the actual provenance-tagged client. -/
noncomputable def indexed (σ : Session) (winning : Bool) : ProbComp (Bool × Option (Fin (budget.accept + budget.finish))) :=
  indexedOf configuration identityIndex identifier rng budget previous
    (tagged (n := n) configuration bounds adversary budget filter guess previous) σ winning

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Forgetting the actual private index returns exactly the original startup-averaged root game. -/
theorem erase (σ : Session) (winning : Bool) :
    Prod.fst <$> indexed (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning =
      RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng
        bounds adversary budget filter guess previous σ winning :=
  erase_of configuration identityIndex identifier rng bounds adversary budget filter guess previous _
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tag_erase (n := n) configuration bounds adversary budget filter guess previous) σ winning

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every true original decision has a private index below the original root-query cap. -/
theorem cover (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (σ : Session) (winning : Bool) :
    ∀ point ∈ support (indexed (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning),
      point.1 = true → point.2.isSome :=
  cover_of configuration identityIndex identifier rng bounds adversary budget filter guess previous _
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tag_erase (n := n) configuration bounds adversary budget filter guess previous)
    (tag_cover configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous) qRead bounded σ winning

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual indexed source satisfies both required root-split laws with its original budget premise. -/
theorem source_root_split_laws (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    (∀ σ winning, Prod.fst <$> indexed (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning =
      RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning) ∧
    ∀ σ winning, ∀ point ∈ support (indexed (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous σ winning),
      point.1 = true → point.2.isSome :=
  ⟨erase configuration identityIndex identifier rng bounds adversary budget filter guess previous,
    cover configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous qRead bounded⟩

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.logged_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.logged_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.uniform_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.uniform_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.root_split_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.root_split_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.tag_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.tag_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.source_root_split_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.source_root_split_laws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedGame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagged]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.tag_cover includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.server_cover,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.beacon_cover,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.win_origin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.logged_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.uniform_map]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.source_root_split_laws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.erase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndex.cover,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tag_erase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries]
