-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverLive
/-! Actual producer and initial-source programs preserve the private key roster at their complete reached model state. -/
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
/-- Empty actual native Beacon and private-pool rows initialize alignment with every prepared family. -/
theorem producer_cold_roster {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
    (pairs : List (MlKem768PublicKey × KemSK))
    (native : RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (empty : native.1.beacons = []) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RootAligned pairs
      (coldProduct (n := n) (native, (RegistrationNativeSecretWordKemPool.empty, none)) cache roots).1.1.1 := by
  change RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RosterAligned pairs [] native.1.beacons
  rw [empty]
  exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_empty pairs


/-- Actual roster lookup identifies the selected prepared public key without an encoding inverse. -/
theorem roster_key_eq {KemSK : Type} {source : RegistrationNativeMldsa.Source}
    (pairs keys : List (MlKem768PublicKey × KemSK))
    (owners : RegistrationNativeBeaconFrontend.State source)
    (aligned : RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RosterAligned pairs keys owners)
    (index : Nat) (expected key : MlKem768PublicKey) (within : index < pairs.length)
    (prepared : (pairs[index]?).map Prod.fst = some expected)
    (found : (owners.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[index]? = some key) : key = expected := by
  have same := RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.aligned_roster
    pairs keys owners aligned index key within found
  rw [prepared] at same
  exact (Option.some.inj same).symm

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
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

/-- The exact configured original indexed callback preserves actual native Beacon/private-key alignment. -/
theorem configured_index_roster (exposed : Bool) (query : (Indexed).Domain) (before : Model)
    (result : (Indexed).Range query × Model) (prior : Roster before)
    (called : result ∈ support ((simulateQ (model exposed)
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks query)).run before)) :
    Roster result.2 := by
  exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.indexed_aligned
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed query before result prior
    (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther] using called)

/-- Arbitrary actual selected producer work retains alignment at the SAME reached model state. -/
theorem producer_program_roster {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value)
    (before : LibState) (result : Value × LibState) (prior : Roster before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept) work).run before)) : Roster result.2.1.1 := by
  have projected : (result.1, result.2.1.1) ∈ support
      (Prod.map id (fun state : LibState => state.1.1) <$> (simulateQ (S selectedAccept) work).run before) := by
    rw [support_map]
    exact ⟨result, called, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase
    configuration created credential selected pairs publicKey challenge candidate selectedAccept work before] at projected
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (fun query => simulateQ (model (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks query))
    Roster (fun query state invariant point supported =>
      configured_index_roster configuration created credential selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) query state point invariant supported)
    work before.1.1 prior (result.1, result.2.1.1) projected
/-- The original actual initial-source client retains the private roster at its SAME complete reached producer state. -/
theorem initial_source_program_roster {Value : Type} (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK)
    (before : LibState)
    (result : (Value × RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState)
    (prior : Roster before.1.1)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)).run before)) :
    Roster result.2.1.1 :=
  producer_program_roster configuration created credential selected pairs publicKey challenge candidate selectedAccept
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)
    before result prior called

/-- Empty-start local Beacon rows supply the roster invariant internally for the original initialized initial source client. -/
theorem initial_cold_source_roster {Value : Type} (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (native : RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (empty : native.1.beacons = [])
    (result : (Value × RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run
        RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial)).run
      (coldProduct (n := n) (native, (RegistrationNativeSecretWordKemPool.empty, none)) cache roots).1)) :
    Roster result.2.1.1 :=
  initial_source_program_roster configuration created credential selected pairs publicKey challenge candidate selectedAccept
    policy refused bit work RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial
    (coldProduct (n := n) (native, (RegistrationNativeSecretWordKemPool.empty, none)) cache roots).1 result
    (producer_cold_roster pairs native cache roots empty) called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.configured_index_roster includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.indexed_aligned]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_program_roster includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_source_roster includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_cold_roster, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_program_roster]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_cold_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_cold_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.roster_key_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.roster_key_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.configured_index_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.configured_index_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_program_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_program_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_program_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_program_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_source_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_source_roster
