-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverRoster
/-! Actual initial dispatch openings retain the same selected prepared public key. -/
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
/-- Every selected actual initial opening retains the prepared public key at the designated creation row. -/
def CapturedKeyI {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (selected : Nat) (expected : MlKem768PublicKey)
    (client : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) : Prop :=
  ∀ held, client.selected = some held → ∀ key,
    (held.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[selected]? = some key → key = expected

/-- A supported original preparation retains the SAME chosen key at the selected family coordinate. -/
theorem prepared_key_coordinates {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (count : Nat) (target : Fin (count + 1))
    (value : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (called : value ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count target)) :
    value.pairs.length = count + 1 ∧ (value.pairs[target.val]?).map Prod.fst = some value.publicKey := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare at called
  obtain ⟨chosen, chosenSupported, rest⟩ := mem_support_bind_peel _ _ called
  obtain ⟨others, othersSupported, rest⟩ := mem_support_bind_peel _ _ rest
  obtain ⟨encapsulated, encapsSupported, done⟩ := mem_support_bind_peel _ _ rest
  simp only [support_pure, Set.mem_singleton_iff] at done
  subst value
  refine ⟨List.length_ofFn, ?_⟩
  have row := PqxdhLiveKemSelection.selected_index [] target chosen others
  simpa only [List.nil_append, List.length_nil, Nat.zero_add, Option.map_some] using congrArg (Option.map Prod.fst) row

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
local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)
local notation "Model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "LibState" => (Model × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) ×
  List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service (n := n)
  configuration created credential selected pairs publicKey challenge candidate
local notation "model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
  (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
  selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
local notation "Roster" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RootAligned pairs
local notation "Client" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK
local notation "InitialSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "handler" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

/-- The actual opening getter exposes the key from the SAME aligned prepared/native roster. -/
theorem producer_get_key (selectedAccept : Nat) (before : LibState)
    (result : RegistrationNativeKemServerState.State n source × LibState)
    (prior : Roster before.1.1) (within : selected < pairs.length)
    (prepared : (pairs[selected]?).map Prod.fst = some publicKey)
    (called : result ∈ support ((S selectedAccept (.inl (.inr (.inl ())))).run before))
    (key : MlKem768PublicKey)
    (found : (result.1.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[selected]? = some key) : key = publicKey := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source
    configuration created credential selected pairs publicKey challenge candidate selectedAccept before] at called
  simp only [support_pure, Set.mem_singleton_iff] at called
  subst result
  apply roster_key_eq pairs before.1.1.1.2.1.1.keys before.1.1.1.1.1.beacons prior selected publicKey key within prepared
  simpa only [RegistrationNativeKemServerState.mask] using found

/-- The literal selected callback captures the key from its actual supported opening getter. -/
theorem initial_selected_build_key (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) (before : LibState)
    (result : (Option PqxdhServerRegistrationPublication.Response ×
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState)
    (prior : Roster before.1.1) (within : selected < pairs.length)
    (prepared : (pairs[selected]?).map Prod.fst = some publicKey)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run client)).run before)) :
    CapturedKeyI selected publicKey result.1.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_selected_run] at called
  obtain ⟨opening, got, rest⟩ := mem_support_bind_peel _ _ called
  obtain ⟨sent, sentSupported, done⟩ := mem_support_bind_peel _ _ rest
  simp only [support_pure, Set.mem_singleton_iff] at done
  subst result
  intro held selectedHeld key found
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected, Option.some.injEq] at selectedHeld
  subst held
  exact producer_get_key configuration created credential selected pairs publicKey challenge candidate
    selectedAccept before opening prior within prepared got key found

/-- Ordinary callbacks keep the actual selected opening while retaining every other reached state. -/
theorem initial_ordinary_key (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (client : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) (before : LibState)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState)
    (prior : CapturedKeyI selected publicKey client)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run client)).run before)) :
    CapturedKeyI selected publicKey result.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary, StateT.run,
    simulateQ_bind, simulateQ_pure] at called
  obtain ⟨point, pointSupported, done⟩ := mem_support_bind_peel _ _ called
  subst result
  exact prior

/-- Transcript-parametric reads keep the SAME captured opening independently of their optional reply and flag. -/
theorem initial_read_key (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) (before : LibState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState)
    (prior : CapturedKeyI selected publicKey client)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead created credential policy refused request).run client)).run before)) :
    CapturedKeyI selected publicKey result.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead, StateT.run,
    simulateQ_bind, simulateQ_pure] at called
  obtain ⟨point, pointSupported, done⟩ := mem_support_bind_peel _ _ called
  subst result
  exact prior

/-- Admitted and refused original challenges retain the selected prepared-key association. -/
theorem initial_challenge_key (selectedAccept : Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) (before : LibState)
    (result : (Option PqxdhServerRegistrationPublication.Response ×
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState)
    (roster : Roster before.1.1) (prior : CapturedKeyI selected publicKey client)
    (within : selected < pairs.length) (prepared : (pairs[selected]?).map Prod.fst = some publicKey)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge bit session left right).run client)).run before)) :
    CapturedKeyI selected publicKey result.1.2 := by
  classical
  by_cases admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge, ite_eq_left admitted,
      StateT.run, simulateQ_bind, simulateQ_pure] at called
    obtain ⟨point, pointSupported, done⟩ := mem_support_bind_peel _ _ called
    subst result
    exact initial_selected_build_key configuration created credential selected pairs publicKey challenge candidate
      selectedAccept bit session left right client before point roster within prepared pointSupported
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge, ite_eq_right admitted,
      StateT.run, simulateQ_pure] at called
    subst result
    exact prior

/-- Each actual initial query jointly retains the private roster and captured selected-key association. -/
theorem initial_query_key (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (query : (InitialSpec).Domain) (client : Client) (before : LibState)
    (result : ((InitialSpec).Range query × Client) × LibState)
    (roster : Roster before.1.1) (prior : CapturedKeyI selected publicKey client)
    (within : selected < pairs.length) (prepared : (pairs[selected]?).map Prod.fst = some publicKey)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((handler policy refused bit query).run client)).run before)) :
    Roster result.2.1.1 ∧ CapturedKeyI selected publicKey result.1.2 := by
  refine ⟨?_, ?_⟩
  · exact initial_source_program_roster configuration created credential selected pairs publicKey challenge candidate
      selectedAccept policy refused bit ((InitialSpec).query query) client before result roster
      (by simpa only [simulateQ_spec_query] using called)
  · rcases query with (query | query) | request
    · exact initial_ordinary_key configuration created credential selected pairs publicKey challenge candidate
        selectedAccept query client before result prior called
    · cases query with
      | build session left right =>
        exact initial_challenge_key configuration created credential selected pairs publicKey challenge candidate
          selectedAccept bit session left right client before result roster prior within prepared called
    · exact initial_read_key configuration created credential selected pairs publicKey challenge candidate
        selectedAccept policy refused request client before result prior called

/-- Adaptive original initial programs retain both facts at the SAME complete reached client and producer state. -/
theorem initial_program_key {Value : Type} (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (work : OracleComp InitialSpec Value) (client : Client) (before : LibState)
    (result : (Value × Client) × LibState)
    (roster : Roster before.1.1) (prior : CapturedKeyI selected publicKey client)
    (within : selected < pairs.length) (prepared : (pairs[selected]?).map Prod.fst = some publicKey)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (handler policy refused bit) work).run client)).run before)) :
    Roster result.2.1.1 ∧ CapturedKeyI selected publicKey result.1.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (handler policy refused bit) (S selectedAccept))
    (fun state : Client × LibState => Roster state.2.1.1 ∧ CapturedKeyI selected publicKey state.1)
    (by
      intro query state invariant reached called
      rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply] at called
      obtain ⟨actual, supported, rfl⟩ := mem_support_map_peel _ _ called
      exact initial_query_key configuration created credential selected pairs publicKey challenge candidate
        selectedAccept policy refused bit query state.1 state.2 actual invariant.1 invariant.2 within prepared supported)
    work (client, before) ⟨roster, prior⟩ point supported

/-- Literal cold client metadata supplies the captured-key invariant internally for the original initialized program. -/
theorem initial_program_cold_key {Value : Type} (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (work : OracleComp InitialSpec Value)
    (native : RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (empty : native.1.beacons = []) (within : selected < pairs.length)
    (prepared : (pairs[selected]?).map Prod.fst = some publicKey)
    (result : (Value × Client) × LibState)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (handler policy refused bit) work).run RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial)).run
      (coldProduct (n := n) (native, (RegistrationNativeSecretWordKemPool.empty, none)) cache roots).1)) :
    Roster result.2.1.1 ∧ CapturedKeyI selected publicKey result.1.2 := by
  exact initial_program_key configuration created credential selected pairs publicKey challenge candidate
    selectedAccept policy refused bit work RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial
    (coldProduct (n := n) (native, (RegistrationNativeSecretWordKemPool.empty, none)) cache roots).1 result
    (producer_cold_roster pairs native cache roots empty)
    (by intro held impossible; cases impossible) within prepared called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_get_key includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.prepared_key_coordinates includes [BeaconcryptCore.Computational.PqxdhLiveKemSelection.selected_index]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_key includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_key]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_cold_key includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_cold_roster, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_key]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.CapturedKeyI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.CapturedKeyI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.prepared_key_coordinates' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.prepared_key_coordinates
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_get_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_get_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_build_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_build_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_challenge_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_cold_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_cold_key
