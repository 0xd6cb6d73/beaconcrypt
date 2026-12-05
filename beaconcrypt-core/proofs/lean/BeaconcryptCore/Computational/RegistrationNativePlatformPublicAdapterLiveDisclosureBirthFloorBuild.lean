-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! The actual source Build preserves earlier peer counter lower bounds and installs the new peer at its own post-sequence-one kernel. Source reservation, publication and installer support are derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
  coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
  (RegistrationNativeMldsa.owned source credential) writer originalContainers

def SourceFloor (views : AdapterPublicWrapperStorage.Views) (floor : Nat) (current : Server) : Prop :=
  ∀ identifier kernel, ((views.peer current.known_ids identifier).bind
    (fun remote => remote.peer.ratchet.refined.kernel)) = some kernel →
      floor ≤ kernel.refined.control.send_sequence.val

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Successful source Build preserves every prior peer counter floor and installs its new peer at the source registration birth counter. -/
theorem program (note : Stage → Log) (self : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (publication : Option Publication)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ (implementation note configuration.view)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before))
    (floor : Nat) (atMostBirth : floor ≤ 1)
    (prior : SourceFloor configuration.views floor self) :
    SourceFloor configuration.views floor current := by
  obtain ⟨cut, published, pending, installPlatform, _publishedEq, _insertBegan, born, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.program_rooted
      coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
      (RegistrationNativeMldsa.owned source credential) writer originalContainers note configuration.view
      self token data publication response current before after supported
  have preserved := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.reserve_map configuration credential note _ publication response current self before after cut
  obtain ⟨publicKey, parsed⟩ := RegistrationNativePlatformPublicAdapterPinArrays.parsed configuration.view configuration.pins
    pending.peer.binding.beacon_identity_public_key
  have peerMap := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_standard
    configuration.views cut.selected pending publicKey parsed (configuration.peerInstall cut.selected pending publicKey)
    response current installPlatform after.2 installed
  have bornCounter := RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.server_counter
    setup.source token.registration.agreement.root pending.peer.ratchet born
  intro identifier kernel found
  rw [peerMap.2] at found
  by_cases same : identifier = response.kid
  · subst identifier
    simp only [Function.update_self, Option.bind_some, AdapterPublicServerInstall.remote] at found
    cases Option.some.inj found
    rw [bornCounter]
    exact atMostBirth
  · rw [Function.update_of_ne same, preserved] at found
    exact prior identifier kernel found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild.program
