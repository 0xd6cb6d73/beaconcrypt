-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlColdFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTrustedFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBundleFrame
/-! Actual publication from the original cold H state carries its internally established root-reference invariant through the two real callbacks. The same complete call supports, parsed packet, original chosen Beacon identity and full frontend image are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhSecretInputKdf (RootOutput)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Cold initialized publication preserves its derived root-reference invariant without a caller invariant or method certificate. -/
theorem cold_publication_supported {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (seed : RootOutput) :
    let cfg := controlRuntime initial prepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    let impl := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ createdAfter raw after packet keys,
      (.ok (some before.1.1.beacons.length), createdAfter) ∈ support (simulateQ impl
        ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge edPin mlPin keyId).run before)) ∧
      (.ok (some raw), after) ∈ support (simulateQ impl
        ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge cfg.writer before.1.1.beacons.length).run createdAfter)) ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
        (TranscriptAuthParts.absSlice raw) = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) = some (cfg.setup.joint.publicKeys seed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      (TranscriptAuthParts.absSlice raw).length = 1490 ∧
      frontendImage after = frontendImage before ∧ InvW cfg.setup.hmac after := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  obtain ⟨createdAfter, raw, after, packet, keys, createdSupport, published, decoded, identityRead, tupleRead, size, image⟩ :=
    publication_supported initial prepared world stop edPin mlPin keyId before seed
  refine ⟨createdAfter, raw, after, packet, keys, createdSupport, published, decoded, identityRead, tupleRead, size, image, ?_⟩
  have createdFrame := RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_trusted_frame cfg
    (RegistrationNativeBeaconFrontend.create cfg.setup source edPin mlPin keyId) before
    (.ok (some before.1.1.beacons.length), createdAfter)
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ createdSupport)
  have publishedFrame := RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_frame cfg
    before.1.1.beacons.length createdAfter (.ok (some raw), after)
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ published)
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_inv cfg.setup.hmac createdAfter after
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_inv cfg.setup.hmac before createdAfter
      (cold_inv cfg.setup.hmac (RegistrationNativeKemServerState.project initial.state, ())) createdFrame)
    publishedFrame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_publication_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_publication_supported
