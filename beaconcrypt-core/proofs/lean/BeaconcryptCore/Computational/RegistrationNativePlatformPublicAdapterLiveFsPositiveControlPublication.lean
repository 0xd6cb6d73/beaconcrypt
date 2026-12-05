-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRuntime
/-! The original chosen-identity Create and successful Bundle are composed at the actual reached complete state. The publication keeps its own parsed packet, owner identity, key tuple and concrete wire length, while the full Server frontend image is carried through both real callbacks. -/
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
variable {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
local notation "cfg" => controlRuntime initial prepared
private noncomputable def createCall {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit) :=
  createH (n := n) (source := source) (P := Unit)
    (controlRuntime initial prepared).setup (controlRuntime initial prepared).checks
    (controlRuntime initial prepared).representation (controlRuntime initial prepared).created
    (controlRuntime initial prepared).selected (controlRuntime initial prepared).pairs
    (controlRuntime initial prepared).publicKey (controlRuntime initial prepared).challenge

private noncomputable def bundleCall {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit) :=
  bundleH (n := n) (source := source) (P := Unit)
    (controlRuntime initial prepared).setup (controlRuntime initial prepared).checks
    (controlRuntime initial prepared).representation (controlRuntime initial prepared).created
    (controlRuntime initial prepared).selected (controlRuntime initial prepared).pairs
    (controlRuntime initial prepared).publicKey (controlRuntime initial prepared).challenge
    (controlRuntime initial prepared).writer

private noncomputable def worldImpl (world : CellService.World) (stop : Direction → Nat) :=
  CellService.impl
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
    world stop + CellService.coins

/-- The same actual Create and Bundle support carries its own decoded publication and unchanged full frontend. -/
theorem publication_supported (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source Unit Unit) (seed : RootOutput) :
    ∃ createdAfter raw after packet keys,
      (.ok (some before.1.1.beacons.length), createdAfter) ∈ support
        (simulateQ (worldImpl world stop) ((createCall initial prepared edPin mlPin keyId).run before)) ∧
      (.ok (some raw), after) ∈ support
        (simulateQ (worldImpl world stop) ((bundleCall initial prepared before.1.1.beacons.length).run createdAfter)) ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
        (TranscriptAuthParts.absSlice raw) = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) =
        some ((cfg).setup.joint.publicKeys seed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      (TranscriptAuthParts.absSlice raw).length = 1490 ∧
      frontendImage after = frontendImage before := by
  obtain ⟨prekey, born, worldOwner, createdAfter, createdSupport, owners⟩ :=
    create_seed_supported (cfg) world stop edPin mlPin keyId before seed
  let owner := RegistrationNativeBeaconBirth.owner (cfg).setup source
    ⟨⟨edPin, keyId⟩, mlPin⟩ seed prekey born worldOwner
  have present : createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner := by
    rw [owners]
    simp only [List.getElem?_append_right, Nat.le_refl, Nat.sub_self, List.getElem?_cons_zero]
    rfl
  obtain ⟨raw, after, published⟩ := bundle_exists controlTag controlHmac
    (cfg).checks (cfg).representation (cfg).created (cfg).selected (cfg).pairs (cfg).publicKey (cfg).challenge
    world stop before.1.1.beacons.length owner createdAfter present rfl
  obtain ⟨selectedOwner, packet, keys, selectedFound, decoded, identityRead, tupleRead, size⟩ :=
    bundle_fields controlTag controlHmac (cfg).checks (cfg).representation (cfg).created (cfg).selected
      (cfg).pairs (cfg).publicKey (cfg).challenge world stop before.1.1.beacons.length
      createdAfter after raw published
  have sameOwner : selectedOwner = owner := Option.some.inj (selectedFound.symm.trans present)
  subst selectedOwner
  refine ⟨createdAfter, raw, after, packet, keys, createdSupport, published, decoded, identityRead, tupleRead, size, ?_⟩
  exact (bundle_image (cfg).setup (cfg).checks (cfg).representation (cfg).created (cfg).selected
    (cfg).pairs (cfg).publicKey (cfg).challenge (cfg).writer before.1.1.beacons.length
    createdAfter (.ok (some raw), after)
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ published)).trans
    (create_image (cfg).setup (cfg).checks (cfg).representation (cfg).created (cfg).selected
      (cfg).pairs (cfg).publicKey (cfg).challenge edPin mlPin keyId before
      (.ok (some before.1.1.beacons.length), createdAfter)
      (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ createdSupport))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_supported
