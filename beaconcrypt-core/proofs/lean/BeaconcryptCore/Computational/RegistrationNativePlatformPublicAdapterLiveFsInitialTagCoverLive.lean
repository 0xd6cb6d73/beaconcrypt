-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverSource
/-! Actual initial-source callbacks retain the producer window and genuine receipt history. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
private theorem snd_predicate {A B : Type} (work : ProbComp (A × B)) (predicate : B → Prop)
    (preserves : ∀ point ∈ support work, predicate point.2)
    (state : B) (called : state ∈ support (Prod.snd <$> work)) : predicate state := by
  obtain ⟨point, supported, equal⟩ := mem_support_map_peel _ _ called
  rw [equal]
  exact preserves point supported

private theorem unit_transport {ι A B σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (left : OracleComp spec A) (right : OracleComp spec B)
    (same : (fun _ => ()) <$> left = (fun _ => ()) <$> right)
    (before : σ) (predicate : σ → Prop)
    (preserves : ∀ point ∈ support ((simulateQ impl right).run before), predicate point.2)
    (result : A × σ) (called : result ∈ support ((simulateQ impl left).run before)) : predicate result.2 := by
  have realized := congrArg (fun work => Prod.snd <$> (simulateQ impl work).run before) same
  simp only [simulateQ_map, StateT.run_map, Functor.map_map] at realized
  have projected : result.2 ∈ support (Prod.snd <$> (simulateQ impl left).run before) := by
    rw [support_map]
    exact ⟨result, called, rfl⟩
  rw [realized] at projected
  exact snd_predicate _ predicate preserves result.2 projected

private theorem nested_preserves {ιA ιB Value σ τ : Type} {A : OracleSpec ιA} {B : OracleSpec ιB}
    (outer : QueryImpl A (StateT σ (OracleComp B))) (inner : QueryImpl B (StateT τ ProbComp))
    (predicate : τ → Prop)
    (steps : ∀ query client before result, predicate before →
      result ∈ support ((simulateQ inner ((outer query).run client)).run before) → predicate result.2)
    (work : OracleComp A Value) (client : σ) (before : τ) (prior : predicate before)
    (result : (Value × σ) × τ)
    (called : result ∈ support ((simulateQ inner ((simulateQ outer work).run client)).run before)) : predicate result.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact OracleComp.simulateQ_run_preserves_inv_of_query (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack outer inner) (fun state => predicate state.2)
    (by
      intro query state invariant reached called
      rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply] at called
      obtain ⟨actual, supported, rfl⟩ := mem_support_map_peel _ _ called
      exact steps query state.1 state.2 actual invariant supported)
    work (client, before) prior point supported

variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service (n := n) configuration created credential
  selected pairs publicKey challenge candidate
local notation "Good" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n)
  configuration created credential selected pairs publicKey challenge candidate
local notation "Window" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.PhaseWindow
local notation "Client" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK
local notation "LowerClient" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK

private theorem low_preserves (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (client : LowerClient) (before : LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1) :
    ∀ point ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none query).run client)).run before),
      Good selectedAccept point.2.2 ∧ Window selectedAccept point.2.1.1 := by
  intro point supported
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLowJoint.client_low_joint
    configuration created credential selected pairs publicKey challenge candidate selectedAccept none query
    client before point prior window supported

/-- Actual ordinary initial callbacks preserve the receipt history and selected-accept window. -/
theorem initial_ordinary_live (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (client : Client) (before : LibState)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  have normal : (simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run client)).run before =
      (fun point : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query × LowerClient) × LibState =>
        ((RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query point.1.1,
          RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary query point.1.1
            { client with lower := point.1.2, sourceOrdinal := client.sourceOrdinal + 1 }), point.2)) <$>
      (simulateQ (S selectedAccept)
        ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl query)).run client.lower)).run before := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary, StateT.run,
      simulateQ_bind, simulateQ_pure, map_eq_pure_bind]
    rfl
  rw [normal] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLowJoint.client_low_joint
    configuration created credential selected pairs publicKey challenge candidate selectedAccept none (.inl query)
    client.lower before point prior window supported

/-- The original transcript-parametric initial read retains the SAME producer window and receipt history. -/
theorem initial_read_live (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : Client) (before : LibState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead created credential policy refused request).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  have normal : (simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead created credential policy refused request).run client)).run before =
      (fun point : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × LowerClient) × LibState =>
        ((point.1.1, { client with lower := point.1.2 }), point.2)) <$>
      (simulateQ (S selectedAccept)
        ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential
          (fun _ opening asked => policy client.transcript opening asked) refused request).run client.lower)).run before := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead, StateT.run,
      simulateQ_bind, simulateQ_pure, map_eq_pure_bind]
    rfl
  rw [normal] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientRead.client_read_joint
    configuration created credential selected pairs publicKey challenge candidate selectedAccept
    (fun _ opening asked => policy client.transcript opening asked) refused request client.lower before point prior window supported
set_option backward.isDefEq.respectTransparency false in
omit material platform ed primitives [PublicWrapperPlatform.Allocator]
  [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
private theorem selected_low_unit (bit : Bool) (session : Nat) (left right : Slice U8) (client : Client) :
(fun _ => ()) <$> ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client) =
      (fun _ => ()) <$> ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none
        (.inl (.inr (.build session (some (if bit then right else left)))))).run client.lower) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow, StateT.run, map_bind, map_pure]

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
  RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild

private theorem selected_from_low (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (client : Client)
    (same : (fun _ => ()) <$> ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client) =
      (fun _ => ()) <$> ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none query).run client.lower))
    (before : LibState) (result : (Option PqxdhServerRegistrationPublication.Response × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  refine unit_transport (σ := LibState) (A := Option PqxdhServerRegistrationPublication.Response × Client)
    (B := RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × LowerClient) (S selectedAccept)
    ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)
    ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none query).run client.lower)
    same before (fun state => Good selectedAccept state.2 ∧ Window selectedAccept state.1.1) ?_ result ?_
  · exact low_preserves (n := n) (source := source) (P := P) (setup := setup) (checks := checks)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept
      query client.lower before prior window
  · exact called

/-- The selected initial Build uses the SAME actual low callback and complete producer poststate. -/
theorem initial_selected_build_live (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : Client) (before : LibState)
    (result : (Option PqxdhServerRegistrationPublication.Response × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  apply selected_from_low (n := n) (source := source) (P := P) (setup := setup) (checks := checks)
    configuration created credential selected pairs publicKey challenge candidate
    selectedAccept bit session left right
    (.inl (.inr (.build session (some (if bit then right else left))))) client
    (selected_low_unit bit session left right client) before result prior window
  exact called

/-- Both admitted and refused initial challenges retain the genuine producer history and window. -/
theorem initial_challenge_live (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : Client) (before : LibState)
    (result : (Option PqxdhServerRegistrationPublication.Response × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge bit session left right).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  classical
  by_cases admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · have normal : (simulateQ (S selectedAccept)
        ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge bit session left right).run client)).run before =
        (fun point : (Option PqxdhServerRegistrationPublication.Response × Client) × LibState =>
          ((point.1.1, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge
            session left right point.1.1 point.1.2), point.2)) <$>
        (simulateQ (S selectedAccept)
          ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)).run before := by
      simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge, StateT.run, ite_eq_left admitted,
        simulateQ_bind, simulateQ_pure, map_eq_pure_bind]
      rfl
    rw [normal] at called
    obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
    exact initial_selected_build_live configuration created credential selected pairs publicKey challenge candidate
      selectedAccept bit session left right client before point prior window supported
  · have normal : (simulateQ (S selectedAccept)
        ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge bit session left right).run client)).run before =
        pure ((none, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge session left right client), before) := by
      simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge, StateT.run, ite_eq_right admitted,
        simulateQ_pure]
      rfl
    rw [normal] at called
    have equal : result = ((none, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge session left right client), before) := by
      simpa only [support_pure, Set.mem_singleton_iff] using called
    cases equal
    exact ⟨prior, window⟩

/-- Every actual initial query retains live producer history, including refused challenges and reads. -/
theorem initial_query_live (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (client : Client) (before : LibState)
    (result : ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit query).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  cases query with
  | inl issued =>
      cases issued with
      | inl ordinary =>
          exact initial_ordinary_live configuration created credential selected pairs publicKey challenge candidate
            selectedAccept ordinary client before result prior window called
      | inr challengeQuery =>
          cases challengeQuery with
          | build session left right =>
              exact initial_challenge_live configuration created credential selected pairs publicKey challenge candidate
                selectedAccept bit session left right client before result prior window called
  | inr request =>
      exact initial_read_live configuration created credential selected pairs publicKey challenge candidate
        selectedAccept policy refused request client before result prior window called

/-- The SAME adaptive initial source program retains the complete producer poststate and its genuine history. -/
theorem initial_program_live (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : Client) (before : LibState) (result : (Value × Client) × LibState)
    (prior : Good selectedAccept before.2) (window : Window selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)).run before)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 :=
  nested_preserves (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit)
    (S selectedAccept) (fun state => Good selectedAccept state.2 ∧ Window selectedAccept state.1.1)
    (fun query client before point invariant supported =>
      initial_query_live configuration created credential selected pairs publicKey challenge candidate selectedAccept
        policy refused bit query client before point invariant.1 invariant.2 supported)
    work client before ⟨prior, window⟩ result called

/-- The actual cold producer has empty receipts and an unused selected getter, for every native/key state. -/
theorem initial_cold_live (selectedAccept : Nat)
    (wordBase : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase
      (T := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    Good selectedAccept (coldProduct (wordBase.1, (wordBase.2.1, none)) cache roots).1.2 ∧
      Window selectedAccept (coldProduct (wordBase.1, (wordBase.2.1, none)) cache roots).1.1.1 := by
  constructor
  · intro entry member
    cases member
  · intro _
    rfl

/-- No live-history or phase promise is needed for the original initial client from its actual cold producer state. -/
theorem initial_program_cold_live (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (wordBase : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase
      (T := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (result : (Value × Client) × LibState)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run
        RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial)).run
      (coldProduct (wordBase.1, (wordBase.2.1, none)) cache roots).1)) :
    Good selectedAccept result.2.2 ∧ Window selectedAccept result.2.1.1 := by
  have cold := initial_cold_live configuration created credential selected pairs publicKey challenge candidate
    selectedAccept wordBase cache roots
  exact initial_program_live configuration created credential selected pairs publicKey challenge candidate selectedAccept
    policy refused bit work RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial
    (coldProduct (wordBase.1, (wordBase.2.1, none)) cache roots).1 result cold.1 cold.2 called

#guard_full_output_values initial_selected_build_live includes [selected_from_low, selected_low_unit]
#guard_full_output_values initial_challenge_live includes [initial_selected_build_live]
#guard_full_output_values initial_query_live includes [initial_ordinary_live, initial_challenge_live, initial_read_live]
#guard_full_output_values initial_program_live includes [nested_preserves, initial_query_live]
#guard_full_output_values initial_program_cold_live includes [initial_program_live, initial_cold_live]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_build_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_build_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_live
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_cold_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_cold_live
