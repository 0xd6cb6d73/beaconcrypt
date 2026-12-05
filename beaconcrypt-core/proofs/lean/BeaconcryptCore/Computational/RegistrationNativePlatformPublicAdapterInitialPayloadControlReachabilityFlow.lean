-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleSize
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupSuccess

/-! The four actual source callbacks of the concrete public control are joined without creating private starting objects. Initial empty owner/replay stores are explicit local inputs; the final initialized endpoint must obtain them from literal startup. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityFlow
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard


variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "runtime" => RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.implementation
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.implementation
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.ordinary
  RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.challenge

private theorem source_support {X : Type} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential source) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec X)
    (before : Native) (previous : Unit) (result : (X × Native) × Unit)
    (supported : result ∈ support (((simulateQ (runtime created owned) work).run before).run previous)) :
    result.1.1 ∈ support work := by
  have packed : (result.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack (runtime created owned query)) work).run (before, previous)) := by
    rw [← RegistrationNativePlatformPackedState.simulate_pack]
    simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map]
    exact Set.mem_image_of_mem _ supported
  apply OracleComp.support_simulateQ_run'_subset
    (fun query => RegistrationNativePlatformPackedState.pack (runtime created owned query)) work (before, previous)
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem _ packed

/-- Every supported execution of the actual four-callback source parser control freezes the unchanged qualifying public target before Build. -/
theorem program (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (bit : Bool) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (noOwners : before.beacons = []) (empty : before.server.consumed = []) (previous : Unit)
    (result : ((Bool × Monitor) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (runtime created owned)
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.program wire bit edPin.to_slice mlPin.to_slice keyId)).run before).run previous)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible crypto codec result.1.1.2.selected = true := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.program,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.create] at supported
  simp only [simulateQ_bind, simulateQ_spec_query, bind_map_left,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createdCall, continued⟩ := supported
  obtain ⟨owner, createdReply, ownerPresent, ownerFresh, ownerBinding, ownerPublicKey, ownership⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks.create created owned edPin mlPin keyId before previous createdResult createdCall
  have createdZero : createdResult.1.1 = .ok (some 0) := by simpa only [noOwners, List.length_nil] using createdReply
  rw [createdZero] at continued
  have ownerZero : createdResult.1.2.beacons[0]? = some owner := by
    simpa only [noOwners, List.length_nil] using ownerPresent
  have afterCreateEmpty : createdResult.1.2.server.consumed = [] := by
    have same := congrArg (fun fields => fields.2.2.1) ownership
    exact same.trans empty
  simp only [RegistrationNativeRawAdapter.resultOption] at continued
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.bundle] at continued
  simp only [simulateQ_bind, simulateQ_spec_query, bind_map_left,
    StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨⟨⟨bundleReply, afterBundle⟩, nextBundle⟩, bundleCall, continued⟩ := continued
  obtain ⟨⟨raw, bundleOk⟩, bundleOwnership⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks.bundle created owned
      0 owner createdResult.1.2 ownerZero ownerFresh createdResult.2 ((bundleReply,afterBundle),nextBundle) bundleCall
  dsimp only at bundleOk bundleOwnership
  rw [bundleOk] at bundleCall continued
  have concreteBundle : (runtime created owned (.inr (.bundle 0)) :
      StateT Native (StateT Unit ProbComp) (RustM (Option Pqxdh.Bytes))) =
      RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformMldsaProgram.coins setup checks configuration.agreement.representation
        created source (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) 0 := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.implementation
    rfl
  have actualBundle := bundleCall
  rw [concreteBundle] at actualBundle
  have rawLength := RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleSize.bundle_size
    RegistrationNativePlatformMldsaProgram.coins created 0 createdResult.1.2 afterBundle createdResult.2 nextBundle raw actualBundle
  have fits : raw.length ≤ Usize.max := by rw [rawLength]; scalar_tac
  obtain ⟨packet, identity, keys, read, identityRead, tupleRead, acceptedKeys⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublished.published
      RegistrationNativePlatformMldsaProgram.coins created 0 createdResult.1.2 afterBundle createdResult.2 nextBundle raw actualBundle
  change RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet at read
  have afterBundleEmpty : afterBundle.server.consumed = [] := by
    have same := congrArg (fun fields => fields.2.2.1) bundleOwnership
    exact same.trans afterCreateEmpty
  dsimp only at continued
  simp only [RegistrationNativeRawAdapter.resultOption, dite_eq_left fits] at continued
  have rawBytes : TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits) = raw := by
    simp only [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice,
      List.map_map, Function.comp_def, ProtocolComposition.absByte_concreteByte]
    exact congrFun List.map_id_fun raw
  have actualRead : RegistrationNativeWire.readInit wire
      (TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)) = some packet := by
    rw [rawBytes]
    exact read
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.accept wire _ packet actualRead] at continued
  simp only [simulateQ_bind, simulateQ_spec_query, bind_map_left,
    StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨acceptedResult, acceptCall, continued⟩ := continued
  have acceptReply := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.configured
    created owned packet identity keys identityRead tupleRead afterBundle afterBundleEmpty nextBundle acceptedResult acceptCall
  rw [acceptReply] at continued
  simp only [RegistrationNativeRawAdapter.resultOption] at continued
  have opening : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary
      (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits))) (some afterBundle.server.sessions.length)
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary (.inr (.bundle 0)) (some raw)
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary
          (.inr (.create edPin.to_slice mlPin.to_slice keyId)) (some 0) {})) =
      RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening edPin mlPin keyId
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits) afterBundle.server.sessions.length := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.opening
    rw [rawBytes]
  rw [opening] at continued
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨challenged, challengeCall, returned⟩ := continued
  have freeChallenge := source_support created owned _ acceptedResult.1.2 acceptedResult.2 challenged challengeCall
  have candidateRead : PqxdhDeploymentTranscript.candidateOf codec
      (TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)) =
      some (RegistrationRootInput.candidate packet) := by
    rw [rawBytes]
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, read, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [returned]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicQueries.eligible wire codec bit
    edPin mlPin keyId (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits) afterBundle.server.sessions.length
    RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.left RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.right
    RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.admissible (RegistrationRootInput.candidate packet) (identity, keys)
    candidateRead acceptedKeys tupleRead challenged.1.1 freeChallenge

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityFlow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityFlow.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityFlow.program
