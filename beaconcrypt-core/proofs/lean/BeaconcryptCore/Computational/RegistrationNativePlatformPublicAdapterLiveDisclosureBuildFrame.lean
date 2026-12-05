-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Every normal actual Build response preserves all source Beacon objects. Token consumption and full primitive, publication, allocation and source-log poststates remain literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
open RegistrationNativePlatformSdkReification (Backend)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open AdapterPublicWrapperStorage
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "Outcome" => RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Both successful and refused active actual Build calls retain every Beacon source object. -/
theorem active (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before)) :
    objects.beacons = before.beacons := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨publication, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, _called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (response, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (response, objects) at returned
    cases returned
  | ok word =>
    have returned := RustM.ok.inj (congrArg Prod.fst same)
    exact (congrArg (fun result => result.2.beacons) returned).symm

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal configured source Build preserves the entire Beacon table for every normal optional response, including missing or consumed session handles and failed application conversion. -/
theorem operation (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    objects.beacons = before.beacons := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none =>
    simp only [selected, mem_support_pure_iff] at supported
    exact congrArg (fun result => result.2.beacons) (RustM.ok.inj (congrArg Prod.fst supported))
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none =>
      simp only [converted, mem_support_pure_iff] at supported
      exact congrArg (fun result => result.2.beacons) (RustM.ok.inj (congrArg Prod.fst supported))
    | some application =>
      rw [converted] at supported
      exact active configuration token (.Some application)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual successful source program inserts only its returned identifier, preserving every other earlier peer entry. -/
theorem program_peers {Log : Type} (credential : RegistrationNativeMldsa.Credential source)
    (note : Stage → Log) (self : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (publication : Option Publication)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
        coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
        (RegistrationNativeMldsa.owned source credential) writer originalContainers note configuration.view)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    ∃ remote, configuration.views.peer current.known_ids =
      Function.update (configuration.views.peer self.known_ids) response.kid (some remote) := by
  obtain ⟨cut, published, pending, installPlatform, _publishedEq, _insertBegan, _born, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.program_rooted
      coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
      (RegistrationNativeMldsa.owned source credential) writer originalContainers note configuration.view
      self token data publication response current before after supported
  have preserved := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.reserve_map configuration credential
    note _ publication response current self before after cut
  obtain ⟨publicKey, parsed⟩ := RegistrationNativePlatformPublicAdapterPinArrays.parsed configuration.view configuration.pins
    pending.peer.binding.beacon_identity_public_key
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_standard
    configuration.views cut.selected pending publicKey parsed (configuration.peerInstall cut.selected pending publicKey)
    response current installPlatform after.2 installed
  exact ⟨AdapterPublicServerInstall.remote pending publicKey, by rw [actual.2, preserved]⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual active source Build installs exactly the returned key identifier and retains every other old peer entry. -/
theorem active_peers (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before)) :
    ∃ remote, configuration.views.peer objects.server.known_ids =
      Function.update (configuration.views.peer before.server.known_ids) response.keyId (some remote) := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨publication, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (some response, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (some response, objects) at returned
    cases returned
  | ok word =>
    rcases word with ⟨optional, current⟩
    cases optional with
    | none =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have impossible := congrArg Prod.fst returned
      change none = some response at impossible
      cases impossible
    | some sourceResponse =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have actualResponse : (⟨TranscriptAuthParts.absSlice sourceResponse.serialized, sourceResponse.kid⟩ :
          PqxdhServerRegistrationPublication.Response) = response := Option.some.inj (congrArg Prod.fst returned)
      have identifier : sourceResponse.kid = response.keyId := congrArg PqxdhServerRegistrationPublication.Response.keyId actualResponse
      have serverEq : current = objects.server := congrArg (fun result => result.2.server) returned
      let credential := configuration.view.mldsa (platform.arcView before.server.identity).mldsa_identity
      have packed : ((publication, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
            coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
            (RegistrationNativeMldsa.owned source credential) writer originalContainers RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage configuration.view)
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1)) := by
        change ((publication, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
            (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage
              coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
              (RegistrationNativeMldsa.owned source credential) writer configuration.view originalContainers query))
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1))
        rw [← RegistrationNativePlatformPackedState.simulate_pack]
        exact (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
      obtain ⟨remote, inserted⟩ := program_peers configuration credential RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage
        before.server token data publication sourceResponse current ((before.backend.1, before.backend.2.2), before.backend.2.1)
        ((primitiveAfter, eventsAfter), platformAfter) packed
      exact ⟨remote, by simpa only [serverEq, identifier] using inserted⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal successful configured Build assigns only its actual returned peer identifier. -/
theorem operation_peers (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    ∃ remote, configuration.views.peer objects.server.known_ids =
      Function.update (configuration.views.peer before.server.known_ids) response.keyId (some remote) := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none => simp [selected] at supported
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none => simp [converted] at supported
    | some application =>
      rw [converted] at supported
      exact active_peers configuration token (.Some application)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.program_peers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.program_peers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.active_peers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.active_peers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation_peers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation_peers
