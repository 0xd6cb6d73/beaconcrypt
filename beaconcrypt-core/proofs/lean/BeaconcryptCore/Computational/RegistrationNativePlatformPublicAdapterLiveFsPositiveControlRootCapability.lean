-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAgreementRequestMatching
/-! The actual root leaf and complete saved-owner driver preserve every preceding coherent opaque handle through real cache extensions. A completed reference is compared at that same reached cache, with original refusals, observations, journals and full states retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- At one actual cache and the same literal symbolic key, two coherent handles are equal by the original constructor/cache equation, without comparing their realized bytes. -/
theorem known_handle_unique (hmac : PqxdhSecretInputKdf.HmacSha512) (cache : RootOracleH.QueryCache)
    (key : Key) (left right : Handle) (first : KnownH hmac cache key left) (second : KnownH hmac cache key right) :
    left = right := by
  cases word : key.word with
  | literal value =>
    simp only [KnownH, word] at first second
    exact first.trans second.symm
  | atom =>
    simp only [KnownH, word] at first second
    exact Option.some.inj (first.symm.trans second)

/-- Every supported actual root-leaf outcome preserves each prior exact key/handle binding, including rejected requests and fresh cache misses. -/
theorem root_leaf_known_keeps (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (key : Key) (handle : Handle)
    (before : StateH n source P KemSK) (result : Option Handle × StateH n source P KemSK)
    (known : KnownH hmac before.2.1 key handle)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    KnownH hmac result.2.2.1 key handle := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    exact known_keeps hmac before.2.1 actual.2.1 key handle known
      (root_cache hmac index _ before.2 actual called)
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    subst result
    exact known

/-- The original presence wrapper and its actual Fixed observation update retain every prior coherent handle at the actual reached cache. -/
theorem root_program_known_keeps (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request) (key : Key) (handle : Handle)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (known : KnownH hmac before.2.2.1 key handle)
    (supported : result ∈ support ((rootProgramH hmac index selected).run before)) :
    KnownH hmac result.2.2.2.1 key handle := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact root_leaf_known_keeps hmac index _ selected.2 key handle before.2 actual known called

variable [AdapterSealPrimitive.Operations]
local notation "HState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- Every actual saved-owner driver query internally preserves prior cache bindings; ordinary effects keep the exact cache and root interception only extends it. -/
theorem beacon_query_known_keeps (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : HState)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query × HState)
    (key : Key) (handle : Handle) (known : KnownH cfg.setup.hmac before.2.2.2.1 key handle)
    (supported : result ∈ support ((beaconDriverFlatH cfg index exposed owner oneTime query).run before)) :
    KnownH cfg.setup.hmac result.2.2.2.2.1 key handle := by
  rw [beacon_flat_h_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  cases query with
  | inl selected =>
    simp only [beaconDriverH, beacon_base_run, support_map] at called
    obtain ⟨reached, rootCalled, rfl⟩ := called
    exact root_program_known_keeps cfg.setup.hmac index selected key handle before.2 reached known rootCalled
  | inr ordinary =>
    have framed := beacon_old_frame cfg exposed owner oneTime ordinary before.1.1 before.1.2 before.2 actual called
    rw [framed.cache]
    exact known

/-- Each finite actual saved-owner program retains old coherent handles through all reached continuations, using its internally proved concrete query laws. -/
theorem beacon_program_known_keeps {Value : Type}
    (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : HState) (result : Value × HState) (key : Key) (handle : Handle)
    (known : KnownH cfg.setup.hmac before.2.2.2.1 key handle)
    (supported : result ∈ support ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime) work).run before)) :
    KnownH cfg.setup.hmac result.2.2.2.2.1 key handle := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ known
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, rest⟩ := supported
    exact ih actual.1 actual.2 result (beacon_query_known_keeps cfg index exposed owner oneTime query before actual key handle known called) rest


local notation "NestedResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- Actual nested Entry preserves the earlier selected handle and derives the completed reference's current capability at the SAME reached cache, for any outer interpreter. -/
theorem beacon_entry_selected_root (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : EnvH) (before : List (Option Handle) × StateH n source P KemSK)
    (result : NestedResult) (service : QueryImpl CellSpec ProbComp)
    (key : Key) (completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (prior : InvW cfg.setup.hmac before.2) (known : KnownH cfg.setup.hmac before.2.2.1 key .root)
    (returned : result.1.1.1 = .ok (.completed .atom (.beacon completed)))
    (same : completed.reference = key)
    (supported : result ∈ support (simulateQ service
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before))) :
    InvW cfg.setup.hmac result.2.2 ∧ result.2.2.1.1.roots completed.reference = .root := by
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset service _ supported
  have invariant := beacon_entry_body_inv cfg index exposed owner oneTime authenticated owners environment before result prior original
  have flattened : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run ((owners, environment), before)) := by
    rw [beacon_flat_h_program_run, support_map]
    exact ⟨result, original, rfl⟩
  have kept := beacon_program_known_keeps cfg index exposed owner oneTime
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
    ((owners, environment), before) _ key .root known flattened
  have current : KnownH cfg.setup.hmac result.2.2.2.1 completed.reference
      (result.2.2.1.1.roots completed.reference) := by
    have outcome := invariant.2
    rw [returned] at outcome
    exact outcome
  rw [← same] at kept
  exact ⟨invariant.1, known_handle_unique cfg.setup.hmac result.2.2.2.1 completed.reference _ .root current kept⟩


local notation "PreparationResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- Actual Build and Finish preparation retain the selected token's earlier cache binding and derive the incoming Entry invariant from the actual retained roster, without a body/frame promise. -/
theorem build_prepare_selected_root_known
    (cfg : Runtime n source P KemSK E base) (service : QueryImpl CellSpec ProbComp)
    (token publicIndex : Nat) (application : Option (Slice U8)) (packet : Option registration.ResponsePacket)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before built : StateH n source P KemSK)
    (reply : RustM (Option (U64 × alloc.vec.Vec U8))) (prepared : PreparationResult)
    (prior : InvW cfg.setup.hmac before) (roster : some ready ∈ before.1.1.server.sessions)
    (selected : before.1.1.roots ready.reference = .root)
    (buildSupported : (reply, built) ∈ support (simulateQ service
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        token application).run before)))
    (preparationSupported : prepared ∈ support (simulateQ service
      ((((prepareFinishH cfg.setup publicIndex packet).run (maskNativeH built.1.1).beacons).run
        (envPartH (maskNativeH built.1.1).server.world)).run
          ([], ((maskNativeH built.1.1, built.1.2), built.2))))) :
    InvW cfg.setup.hmac prepared.2.2 ∧ KnownH cfg.setup.hmac prepared.2.2.2.1 ready.reference .root := by
  have originalBuild := PqxdhDeploymentEnvironment.support_simulateQ_subset service _ buildSupported
  have originalPreparation := PqxdhDeploymentEnvironment.support_simulateQ_subset service _ preparationSupported
  have live := prior.live (some ready) roster ready rfl
  rw [selected] at live
  have fields := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.build_fields cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
    token application before (reply, built) originalBuild
  have builtKnown : KnownH cfg.setup.hmac built.2.1 ready.reference .root := by
    rw [fields.1]
    exact live
  have builtInv := build_inv cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
    token application before (reply, built) prior originalBuild
  have framed := prepare_finish_frame cfg (maskNativeH built.1.1).beacons
    (envPartH (maskNativeH built.1.1).server.world) ([], ((maskNativeH built.1.1, built.1.2), built.2))
    publicIndex packet prepared originalPreparation
  have actualInv := referenceFrame_inv cfg.setup.hmac _ prepared.2.2
    (inv_mask cfg.setup.hmac built builtInv) framed
  constructor
  · exact actualInv
  · rw [framed.cache]
    exact builtKnown

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.known_handle_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.known_handle_unique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_known_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_known_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_known_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_known_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_query_known_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_query_known_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_program_known_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_program_known_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_entry_selected_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_entry_selected_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_prepare_selected_root_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_prepare_selected_root_known
