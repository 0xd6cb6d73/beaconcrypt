-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCreationPool
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublicationSelection
/-! The actual cold provider and original Prepared discharge reserved-pair availability internally. Raw constructor and publication fields retain the private handle, complete pool and the same packet’s decoded KEM public key. Owner indices and root-cache ordinals remain separate coordinates, and no cryptographic injectivity is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index parsed : Nat)

set_option backward.isDefEq.respectTransparency false in
/-- Raw Bundle maps only its reply and preserves the complete provider reached before that original callback. -/
theorem raw_bundle_provider_view (impl : QueryImpl CellSpec ProbComp) (owner : Nat)
    (before : StateH n source P KemSK)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ impl
      ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before))) :
    providerView result.2 = providerView before := by
  rw [raw_bundle_run, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact bundle_provider_view_simulated cfg impl owner before actual member

end Generic
section Packet
private theorem beacon_pq_roundtrip (key : PqxdhKemIndCca.MlKem768PublicKey) :
    RegistrationRootInput.pqKey (RegistrationNativeBeaconFrontend.pqArray key) = key := by
  apply Subtype.ext
  simp [RegistrationRootInput.pqKey, RegistrationNativeBeaconFrontend.pqArray, absBytes, List.map_map, Function.comp_def]

/-- The same original successful Bundle packet retains its actual owner's unsigned KEM key in the decoded tuple. -/
theorem free_bundle_packet_pq {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (mlSource : RegistrationNativeMldsa.Source)
    (index : Nat) (owners ownersAfter : RegistrationNativeBeaconFrontend.State mlSource)
    (env envAfter : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet)
    (supported : ((.ok (some bytes), ownersAfter), envAfter) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n) setup mlSource RegistrationNativeConcreteCodec.wire index).run owners).run env)) :
    ∃ selected, owners[index]? = some selected ∧
      (PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet)).map
        PqxdhEd25519EufCma.Phase1KeyTuple.pqKey = some selected.kemPublic := by
  obtain ⟨selected, oneTime, published, beforeOwners, beforeEnv, duringOwners, duringEnv, found, encoded, called⟩ :=
    RegistrationNativeKemBirthOwners.bundle_receipt setup mlSource RegistrationNativeConcreteCodec.wire index
      owners env bytes ownersAfter envAfter supported
  subst bytes
  have original := RegistrationNativeBeaconPublication.nested_support mlSource
    (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup mlSource index selected)
    (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit
      ⟨selected.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup selected)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ selected.pin)
    beforeOwners duringOwners beforeEnv duringEnv (.ok (.Ok published)) called
  have tuple := concrete_begin_tuple ⟨selected.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup selected)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ selected.pin published original
  have candidate : PqxdhDeploymentTranscript.candidateOf
      (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) published.encoded =
      some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, decoded, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some] at tuple
  exact ⟨selected, found, (congrArg (Option.map PqxdhEd25519EufCma.Phase1KeyTuple.pqKey) tuple).trans
    (congrArg some (beacon_pq_roundtrip selected.kemPublic))⟩

end Packet
section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

set_option backward.isDefEq.respectTransparency false in
/-- The actual cold raw Create derives private handle zero and the exact original pair append without a caller availability condition. -/
theorem control_raw_create_pool (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (result : (Option Nat × List (Option Handle)) × StateH n source Unit Unit)
    (supported : result ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
        (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ()))))) :
    let cfg := controlRuntime initial controlPrepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    result.1 = (some before.1.1.beacons.length, []) ∧
      (∃ identity scalar worldOwner, result.2.1.1.beacons = before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner
        cfg.setup source ⟨⟨edPin, keyId⟩, mlPin⟩ identity scalar (0, PqxdhHypothesisWitness.zeroKemKey) worldOwner]) ∧
      providerView result.2 =
        ((RegistrationNativeSecretWordKemPool.created RegistrationNativeSecretWordKemPool.empty
          (PqxdhHypothesisWitness.zeroKemKey, ())).2, none) := by
  dsimp only
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  rw [raw_create_run, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  have available : cfg.pairs[before.1.2.1.1.keys.length]? = some (PqxdhHypothesisWitness.zeroKemKey, ()) := rfl
  have fields := create_reserved_fields_simulated cfg impl edPin mlPin keyId before
    (PqxdhHypothesisWitness.zeroKemKey, ()) available actual member
  exact ⟨congrArg (fun reply => (RegistrationNativeRawAdapter.resultOption reply, ([] : List (Option Handle)))) fields.1, fields.2⟩

/-- The same actual raw Create and later Bundle support retain the genuine first private pair and absent getter marker. -/
theorem control_raw_publication_pool (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsedCreate parsedBundle owner : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (createdReply : Option Nat × List (Option Handle)) (createdAfter published : StateH n source Unit Unit)
    (bundledReply : Option Pqxdh.Bytes × List (Option Handle))
    (created : (createdReply, createdAfter) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsedCreate (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
        (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (bundled : (bundledReply, published) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsedBundle (.inl (.inr (.bundle owner)))).run createdAfter))) :
    providerView published =
      ((RegistrationNativeSecretWordKemPool.created RegistrationNativeSecretWordKemPool.empty
        (PqxdhHypothesisWitness.zeroKemKey, ())).2, none) :=
  (raw_bundle_provider_view (controlRuntime initial controlPrepared) index parsedBundle impl owner createdAfter
    (bundledReply, published) bundled).trans
      (control_raw_create_pool initial impl index parsedCreate edPin mlPin keyId (createdReply, createdAfter) created).2.2

/-- The real created pool has one private slot at zero; the original duplicated Prepared bytes do not collapse its logical positions. -/
theorem control_created_provider_slots :
    let provider : RegistrationNativeSecretWordKemProvider.State Unit :=
      ((RegistrationNativeSecretWordKemPool.created RegistrationNativeSecretWordKemPool.empty
        (PqxdhHypothesisWitness.zeroKemKey, ())).2, none)
    provider.1.keys[0]? = some (PqxdhHypothesisWitness.zeroKemKey, ()) ∧
      provider.1.keys.length = 1 ∧ provider.2 = none := ⟨rfl, rfl, rfl⟩

/-- The same actual H Bundle packet decodes the actual selected owner's KEM public key. -/
theorem control_bundle_packet_pq (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat) (owner : Nat)
    (before after : StateH n source Unit Unit) (bytes : alloc.vec.Vec U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice bytes) = some packet)
    (supported : (.ok (some bytes), after) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial prepared).setup.source world stop + CellService.coins)
      ((bundleH (controlRuntime initial prepared).setup (controlRuntime initial prepared).checks
        (controlRuntime initial prepared).representation (controlRuntime initial prepared).created
        (controlRuntime initial prepared).selected (controlRuntime initial prepared).pairs (controlRuntime initial prepared).publicKey
        (controlRuntime initial prepared).challenge (controlRuntime initial prepared).writer owner).run before))) :
    ∃ selected, before.1.1.beacons[owner]? = some selected ∧
      (PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet)).map
        PqxdhEd25519EufCma.Phase1KeyTuple.pqKey = some selected.kemPublic := by
  let cfg := controlRuntime initial prepared
  obtain ⟨ownersAfter, envAfter, _reached, _frame, original⟩ := bundle_free_supported controlTag controlHmac cfg.checks
    cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge world stop owner before (.ok (some bytes), after) supported
  exact free_bundle_packet_pq (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
    source owner (maskNativeH before.1.1).beacons ownersAfter (envPartH (maskNativeH before.1.1).server.world) envAfter
    (TranscriptAuthParts.absSlice bytes) packet decoded original

set_option backward.isDefEq.respectTransparency false in
/-- The same successful raw Bundle bytes retain their decoded owner's KEM key through the actual Rust reply projection. -/
theorem control_raw_bundle_packet_pq (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat) (index parsed owner : Nat)
    (before after : StateH n source Unit Unit) (bytes : Pqxdh.Bytes) (observed : List (Option Handle))
    (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet)
    (supported : ((some bytes, observed), after) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial prepared).setup.source world stop + CellService.coins)
      ((lowH (controlRuntime initial prepared) index parsed (.inl (.inr (.bundle owner)))).run before))) :
    ∃ selected, before.1.1.beacons[owner]? = some selected ∧
      (PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet)).map
        PqxdhEd25519EufCma.Phase1KeyTuple.pqKey = some selected.kemPublic := by
  rw [raw_bundle_run, simulateQ_map, support_map] at supported
  obtain ⟨⟨reply, reached⟩, member, returned⟩ := supported
  cases reply with
  | fail error => simp [RegistrationNativePlatformBundleEncodingMap.optional, RegistrationNativeRawAdapter.resultOption] at returned
  | div => simp [RegistrationNativePlatformBundleEncodingMap.optional, RegistrationNativeRawAdapter.resultOption] at returned
  | ok value =>
    cases value with
    | none => simp [RegistrationNativePlatformBundleEncodingMap.optional, RegistrationNativeRawAdapter.resultOption] at returned
    | some actualBytes =>
      have sameBytes : TranscriptAuthParts.absSlice actualBytes = bytes :=
        Option.some.inj (congrArg (fun result => result.1.1) returned)
      exact control_bundle_packet_pq initial prepared world stop owner before reached actualBytes packet
        (by rw [sameBytes]; exact decoded) member

/-- The actual raw Create and its same returned owner's Bundle internally select the original challenge public key. -/
theorem control_raw_publication_pq (initial : RegistrationNativeExperiment.Initial n Unit source)
    (world : CellService.World) (stop : Direction → Nat) (index parsedCreate parsedBundle : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (createdReply : Option Nat × List (Option Handle)) (createdAfter published : StateH n source Unit Unit)
    (bytes : Pqxdh.Bytes) (observed : List (Option Handle)) (packet : registration.InitPacket)
    (created : (createdReply, createdAfter) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial controlPrepared).setup.source world stop + CellService.coins)
      ((lowH (controlRuntime initial controlPrepared) index parsedCreate (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
        (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (bundled : ((some bytes, observed), published) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial controlPrepared).setup.source world stop + CellService.coins)
      ((lowH (controlRuntime initial controlPrepared) index parsedBundle (.inl (.inr (.bundle
        (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length)))).run createdAfter)))
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet) :
    (PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet)).map
      PqxdhEd25519EufCma.Phase1KeyTuple.pqKey = some PqxdhHypothesisWitness.zeroKemKey := by
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  have fields := control_raw_create_pool initial
    (CellService.impl cfg.setup.source world stop + CellService.coins) index parsedCreate edPin mlPin keyId
    (createdReply, createdAfter) created
  obtain ⟨identity, scalar, worldOwner, owners⟩ := fields.2.1
  let actualOwner := RegistrationNativeBeaconBirth.owner cfg.setup source ⟨⟨edPin, keyId⟩, mlPin⟩
    identity scalar (0, PqxdhHypothesisWitness.zeroKemKey) worldOwner
  have present : createdAfter.1.1.beacons[before.1.1.beacons.length]? = some actualOwner := by
    rw [owners]
    change (before.1.1.beacons ++ [actualOwner])[before.1.1.beacons.length]? = some actualOwner
    simp only [List.getElem?_append_right, Nat.le_refl, Nat.sub_self, List.getElem?_cons_zero]
  obtain ⟨selected, found, keys⟩ := control_raw_bundle_packet_pq initial controlPrepared world stop index parsedBundle
    before.1.1.beacons.length createdAfter published bytes observed packet decoded bundled
  have same : selected = actualOwner := Option.some.inj (found.symm.trans present)
  subst selected
  exact keys

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_packet_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_packet_pq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_create_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_create_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_publication_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_publication_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_provider_slots' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_provider_slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_packet_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_packet_pq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_bundle_packet_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_bundle_packet_pq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_publication_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_raw_publication_pq
