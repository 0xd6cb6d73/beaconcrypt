-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Actual source Builder reservation preserves the complete existing peer map. Its same successful source program then assigns the actual retained kernel at its own moved token root, using the existing primitive object and mutable-container contracts internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep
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
/-- Literal active source Build success retains all old source peer positions and installs its moved-token origin at the actual returned public key identifier. -/
theorem active_success (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before))
    (origins : U64 → ratchet.RatchetChain × ratchet.RatchetChain)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto configuration.views origins before.server) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto configuration.views
      (Function.update origins response.keyId (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.serverOrigins setup.source token.registration.agreement.root)) objects.server := by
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
      have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.positioned configuration credential
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage before.server token data publication sourceResponse current
        ((before.backend.1, before.backend.2.2), before.backend.2.1) ((primitiveAfter, eventsAfter), platformAfter) packed origins prior
      rw [identifier, serverEq] at positioned
      exact positioned

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual successful configured source Build reads its own live successful-session token and assigns only the returned peer to that exact token root. -/
theorem operation_success (before : State) (handle : Nat) (payload : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload))
    (origins : U64 → ratchet.RatchetChain × ratchet.RatchetChain)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto configuration.views origins before.server) :
    ∃ token, before.tokens handle = some token ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto configuration.views
        (Function.update origins response.keyId (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.serverOrigins setup.source token.registration.agreement.root)) objects.server := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none => simp [selected] at supported
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
    | none => simp [converted] at supported
    | some application =>
      rw [converted] at supported
      exact ⟨token, rfl, active_success configuration token (.Some application)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend supported origins prior⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep.active_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep.active_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep.operation_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildSourceStep.operation_success
