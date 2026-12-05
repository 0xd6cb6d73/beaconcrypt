-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual successful map reservation in the same source Build cut preserves every earlier peer entry. -/
theorem reserve_map (note : Stage → Log) (allowed : RegistrationNativePlatformPublicAdapterBuildProgram.Spec.Domain → Prop)
    (publication : Option Publication) (response : beaconcrypt_public_wrapper.server.RegResponse) (current self : Server)
    (before after : (Backend n KemSK × List Log) × P)
    (cut : RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.Cut
      (implementation note configuration.view) allowed publication response current self before after) :
    configuration.views.peer cut.selected.known_ids = configuration.views.peer self.known_ids := by
  have actual : ((.ok (.Ok (), cut.known), cut.middle.1), cut.middle.2) ∈ support
      (((RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential)
        writer configuration.view originalContainers (.inr (.inr (.inl self.known_ids)))).run cut.reserveBefore.1).run cut.reserveBefore.2) :=
    (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp cut.reserveCalled
  have projected : ((.ok (.Ok (), cut.known), cut.middle.1.1), cut.middle.2) ∈ support
      ((Prod.map id Prod.fst <$>
        (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical note coins setup codec configuration.keyView
          configuration.sealFailure allocation helper configuration.erased (RegistrationNativeMldsa.owned source credential)
          writer configuration.view originalContainers (.inr (.inr (.inl self.known_ids)))).run cut.reserveBefore.1).run cut.reserveBefore.2) := by
    rw [StateT.run_map, support_map]
    exact ⟨((.ok (.Ok (), cut.known), cut.middle.1), cut.middle.2), actual, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterBuildProgramStages.query_erase] at projected
  simp only [RegistrationNativePlatformPublicAdapterBuildSource.handler, StateT.run_lift,
    bind_pure_comp, StateT.run_map] at projected
  rw [configuration.peerReserve] at projected
  simp only [StateT.run_map, Functor.map_map, support_map] at projected
  obtain ⟨⟨result, next⟩, called, same⟩ := projected
  have resultEq : result = (.Ok (), cut.known) := RustM.ok.inj (congrArg (fun value => value.1.1) same)
  rw [resultEq] at called
  have footprint := configuration.peerFootprint self.known_ids cut.reserveBefore.2 (.Ok (), cut.known) next called
  rw [cut.selectedEq]
  funext identifier
  exact footprint identifier

noncomputable def serverOrigins (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : ratchet.RatchetChain) :
    ratchet.RatchetChain × ratchet.RatchetChain :=
  (RawCtxSourceChainHandles.chainOf hkdf id (.initialFirst (.root root)),
    RawCtxSourceChainHandles.chainOf hkdf id (.initialSecond (.root root)))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual supported successful configured source Build preserves all earlier peer positions and installs its exact own source-token root at its actual returned handle. -/
theorem positioned (note : Stage → Log) (self : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (publication : Option Publication)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ (implementation note configuration.view)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before))
    (origins : U64 → ratchet.RatchetChain × ratchet.RatchetChain)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto configuration.views origins self) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto configuration.views
      (Function.update origins response.kid (serverOrigins setup.source token.registration.agreement.root)) current := by
  obtain ⟨cut, published, pending, installPlatform, _publishedEq, _insertBegan, born, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.program_rooted
      coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
      (RegistrationNativeMldsa.owned source credential) writer originalContainers note configuration.view
      self token data publication response current before after supported
  have preserved := reserve_map configuration credential note _ publication response current self before after cut
  have selectedPrior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned setup.source.crypto
      configuration.views origins cut.selected := by
    intro identifier kernel found
    rw [preserved] at found
    exact prior identifier kernel found
  obtain ⟨publicKey, parsed⟩ := RegistrationNativePlatformPublicAdapterPinArrays.parsed configuration.view configuration.pins
    pending.peer.binding.beacon_identity_public_key
  have peerMap := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_standard
    configuration.views cut.selected pending publicKey parsed (configuration.peerInstall cut.selected pending publicKey)
    response current installPlatform after.2 installed
  have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_positioned
    setup.source token.registration.agreement.root pending.peer.ratchet born
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.map_positioned setup.source.crypto configuration.views
    origins (serverOrigins setup.source token.registration.agreement.root) cut.selected current pending publicKey response.kid
    peerMap.2 selectedPrior positioned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.reserve_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.reserve_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.positioned
