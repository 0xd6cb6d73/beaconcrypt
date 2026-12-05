-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptClient
/-! Selected and refused initial callbacks retain the SAME designation History. -/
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
private theorem final_state_transport {ι A B σ : Type} {spec : OracleSpec ι}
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
  obtain ⟨point, supported, equal⟩ := mem_support_map_peel _ _ projected
  rw [equal]
  exact preserves point supported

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
local notation "Model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "LibState" => (Model × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) ×
  List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service (n := n)
  configuration created credential selected pairs publicKey challenge candidate
local notation "Lower" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "History" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History
local notation "wire" => RegistrationNativeConcreteCodec.wire
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

local notation "Client" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK
local notation "Prefix" => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix

omit material platform ed primitives [PublicWrapperPlatform.Allocator]
  [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
private theorem selected_history_unit (bit : Bool) (session : Nat) (left right : Slice U8) (client : Client) :
    (fun _ => ()) <$> ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client) =
      (fun _ => ()) <$> ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none
        (.inl (.inr (.build session (some (if bit then right else left)))))).run client.lower) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow, StateT.run, map_bind, map_pure]

/-- The SAME selected Build retains designation History, including its actual reached producer state. -/
theorem initial_selected_history (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : Client) (before : LibState)
    (result : (Option PqxdhServerRegistrationPublication.Response × Client) × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)).run before)) :
    History wire (Prefix result.1.2.transcript) result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  have transcript : result.1.2.transcript = client.transcript := by
    have actual := called
    rw [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_selected_run] at actual
    obtain ⟨opening, got, rest⟩ := mem_support_bind_peel _ _ actual
    obtain ⟨sent, sentSupported, terminal⟩ := mem_support_bind_peel _ _ rest
    simp only [support_pure, Set.mem_singleton_iff] at terminal
    subst result
    rfl
  rw [transcript]
  refine final_state_transport (σ := LibState)
    (A := Option PqxdhServerRegistrationPublication.Response × Client)
    (B := Option PqxdhServerRegistrationPublication.Response × Lower) (S selectedAccept)
    ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)
    ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none
      (.inl (.inr (.build session (some (if bit then right else left)))))).run client.lower)
    (selected_history_unit bit session left right client) before
    (fun state => History wire (Prefix client.transcript) state.2 state.1.1.1.1.1.parsedAccepts state.1.1.1.1.1.server.sessions.length)
    ?_ result ?_
  · intro point supported
    have quiet := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet
      configuration created credential selected pairs publicKey challenge candidate selectedAccept none
      (.inl (.inr (.build session (some (if bit then right else left))))) client.lower before point True.intro prior supported
    rw [quiet.1, quiet.2.1, quiet.2.2]
    exact history
  · exact called

/-- Both admitted and refused initial challenges preserve the actual designation History. -/
theorem initial_challenge_history (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : Client) (before : LibState)
    (result : (Option PqxdhServerRegistrationPublication.Response × Client) × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge bit session left right).run client)).run before)) :
    History wire (Prefix result.1.2.transcript) result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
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
    have kept := initial_selected_history configuration created credential selected pairs publicKey challenge candidate
      selectedAccept bit session left right client before point prior history supported
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, List.append_nil] using kept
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
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterChallenge,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, List.append_nil] using history

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.final_state_transport, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.selected_history_unit, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_history, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refuseChallenge]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_history
