-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlTupleBytes
import BeaconcryptCore.Computational.RegistrationNativeIdentityPublication
import BeaconcryptCore.Computational.RegistrationNativeKemBirthOwners
/-! The same original successful free Bundle receipt yields its selected owner, decoded identity, unsigned key tuple and exact concrete wire size. Actual H publication uses its checked full-state support witness; no private wrapper, alternate packet or callback/source premise is substituted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- Every supported original successful Bundle supplies the same decoded owner identity, candidate tuple and full concrete Init length. -/
theorem free_bundle_fields {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (mlSource : RegistrationNativeMldsa.Source)
    (index : Nat) (owners ownersAfter : RegistrationNativeBeaconFrontend.State mlSource)
    (env envAfter : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), ownersAfter), envAfter) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n) setup mlSource RegistrationNativeConcreteCodec.wire index).run
        owners).run env)) :
    ∃ selected packet keys,
      owners[index]? = some selected ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) =
        some (setup.joint.publicKeys selected.identitySeed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      raw.length = 1490 := by
  obtain ⟨selected, oneTime, published, beforeOwners, beforeEnv, duringOwners, duringEnv,
    found, encoded, called⟩ := RegistrationNativeKemBirthOwners.bundle_receipt
      setup mlSource RegistrationNativeConcreteCodec.wire index owners env raw ownersAfter envAfter supported
  have original := RegistrationNativeBeaconPublication.nested_support mlSource
    (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup mlSource index selected)
    (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit
      ⟨selected.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup selected)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ selected.pin)
    beforeOwners duringOwners beforeEnv duringEnv (.ok (.Ok published)) called
  have identityReceipt : RegistrationNativeIdentityPublication.PublishedKey RegistrationNativeConcreteCodec.wire.encodeInit
      (setup.joint.publicKeys selected.identitySeed).ed25519 published := by
    simpa only [RegistrationNativeBeaconFrontend.inputs, PqxdhPhase2InputBytes.word_rootArray] using
      RegistrationNativeIdentityPublication.begin_key RegistrationNativeConcreteCodec.wire.encodeInit
        ⟨selected.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup selected)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ selected.pin published original
  obtain ⟨packet, decoded, identity⟩ := RegistrationNativeIdentityPublication.decoded_key
    RegistrationNativeConcreteCodec.wire
      (fun view bytes written => RegistrationNativeConcreteCodec.init_readback view bytes written)
      (setup.joint.publicKeys selected.identitySeed).ed25519 published identityReceipt
  have tuple := concrete_begin_tuple ⟨selected.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup selected)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ selected.pin published original
  have candidate : PqxdhDeploymentTranscript.candidateOf
      (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) published.encoded =
      some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, decoded, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some] at tuple
  subst raw
  refine ⟨selected, packet, _, found, decoded, identity, tuple, ?_⟩
  obtain ⟨view, written, _⟩ := identityReceipt
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded] at written
  injection written with sameBytes
  exact sameBytes ▸ RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded_length view

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
variable {n : Nat} (tag : RootOutput) (hmac : HmacSha512)
variable (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac))
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Unit))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "TS" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac
local notation "actualWriter" => RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit) (fun _ => pure (core.result.Result.Ok ()))
local notation "actualTrusted" => trustedCreateH (n := n) (source := source) (P := Unit) TS checks representation created selected pairs publicKey challenge
local notation "actualBundle" => bundleH (n := n) (source := source) (P := Unit) TS checks representation created selected pairs publicKey challenge actualWriter


/-- The same actual successful H Bundle reply supplies its own decoded identity, tuple and complete wire length. -/
theorem bundle_fields (world : CellService.World) (stop : Direction → Nat) (index : Nat)
    (before after : StateH n source Unit Unit) (raw : alloc.vec.Vec U8)
    (supported : (.ok (some raw), after) ∈ support
      (simulateQ (CellService.impl (TS).source world stop + CellService.coins) ((actualBundle index).run before))) :
    ∃ owner packet keys,
      before.1.1.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) =
        some ((TS).joint.publicKeys owner.identitySeed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      (TranscriptAuthParts.absSlice raw).length = 1490 := by
  obtain ⟨ownersAfter, envAfter, reached, frame, original⟩ := bundle_free_supported
    tag hmac checks representation created selected pairs publicKey challenge world stop index before
      (.ok (some raw), after) supported
  exact free_bundle_fields
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source index
    (maskNativeH before.1.1).beacons ownersAfter (envPartH (maskNativeH before.1.1).server.world) envAfter
    (TranscriptAuthParts.absSlice raw) original

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_fields
