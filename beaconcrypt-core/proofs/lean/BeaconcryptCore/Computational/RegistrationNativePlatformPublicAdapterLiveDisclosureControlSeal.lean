-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter
import BeaconcryptCore.Computational.RawCtxSourceSeal
/-! Actual dynamic source sealing leaves for the functional control retain the original primitive counters, shared hash cache and platform state. Small-body capacity success is derived separately from the actual serializer; no whole-source successful-record premise is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup crypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
variable {Reader Response : Type}

abbrev M := StateT PqxdhRecordLiftWorld.Primitive (StateT Unit ProbComp)

def charge (kind : RawCtxMixedOwner.CallKind) (before : PqxdhRecordLiftWorld.Primitive) :=
  ({ before.1 with native := Function.update before.1.native kind (before.1.native kind + 1) }, before.2)

noncomputable def service (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    QueryImpl RawCtxSourceSeal.SealSpec M
  | .inl input => RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame (.inr (.inl input))
  | .inr (.inl bytes) => RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame (.inr (.inr (.inr (.inl bytes))))
  | .inr (.inr frame) => RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame (.inr (.inr (.inr (.inr frame))))

private theorem map_apply {S A B : Type} (observe : A → B) (work : StateT S ProbComp A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The actual source AEAD reply preserves its body and detached tag with the literal primitive charge. -/
theorem aead (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSeal.AeadInput) (before : PqxdhRecordLiftWorld.Primitive) :
    (service hmac codec (.inl input)).run before =
      pure (some (input.plaintext, List.replicate 16 0), charge .sealing before) := by
  change StateT.lift ((PqxdhRecordLiftWorld.primitives (setup hmac) codec (.inr (.inl input))).run before) = _
  unfold PqxdhRecordLiftWorld.primitives PqxdhDeploymentNative.primitives
  dsimp only [StateT.run]
  have leaf := RawCtxMixedShared.shared_sealing (setup hmac).source.crypto codec.frameWrite
    (RawCtxSourceHkdf.kdfImpl (setup hmac).source) input ((), before.2)
  dsimp only [StateT.run] at leaf
  rw [leaf]
  simp only [simulateQ_pure]
  rfl

/-- A reached actual source commitment query always returns its complete64-byte digest, with the original cache and counted draws retained. -/
theorem hash_support (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bytes : Pqxdh.Bytes) (before : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (result : (Option Pqxdh.Bytes × PqxdhRecordLiftWorld.Primitive) × Unit)
    (supported : result ∈ support (((service hmac codec (.inr (.inl bytes))).run before).run previous)) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1.1 = some digest.toList := by
  change result ∈ support ((StateT.lift ((PqxdhRecordLiftWorld.primitives (setup hmac) codec
    (.inr (.inr (.inr (.inl bytes))))).run before) : StateT Unit ProbComp _).run previous) at supported
  rw [StateT.run_lift] at supported
  simp only [bind_pure_comp, support_map] at supported
  obtain ⟨raw, called, rfl⟩ := supported
  unfold PqxdhRecordLiftWorld.primitives PqxdhDeploymentNative.primitives at called
  dsimp only [StateT.run] at called
  have leaf := RawCtxMixedShared.shared_hash (setup hmac).source.crypto codec.frameWrite
    (RawCtxSourceHkdf.kdfImpl (setup hmac).source) bytes ((), before.2)
  dsimp only [StateT.run] at leaf
  rw [leaf] at called
  simp only [bind_pure_comp, simulateQ_map, map_apply, Functor.map_map, support_map] at called
  obtain ⟨drawn, _drawn, rfl⟩ := called
  exact ⟨drawn.1.1, rfl⟩

/-- The actual record writer returns its real complete frame with its exact reached native charge. -/
theorem writer (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (frame : RawCtxReceive.DecodedFrame) (small : frame.payload.length ≤ 100)
    (before : PqxdhRecordLiftWorld.Primitive) :
    (service hmac codec (.inr (.inr frame))).run before =
      pure (some (CborTransport.render frame), charge .writer before) := by
  change (do
    let output ← RegistrationNativePlatformOrdinaryWriter.write reserveFrame frame
    pure (output, RegistrationNativePlatformOrdinaryWorld.chargeWriter before) : StateT Unit ProbComp _) = _
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_write frame small]
  rfl

/-- The complete actual source seal returns its real committed frame on every supported control outcome. -/
theorem seal_support (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSend.SealInput) (ad : input.context.associatedData.length = 151)
    (small : input.context.plaintext.length ≤ 20) (before : PqxdhRecordLiftWorld.Primitive) (previous : Unit)
    (result : (Option Pqxdh.Bytes × PqxdhRecordLiftWorld.Primitive) × Unit)
    (supported : result ∈ support ((((simulateQ (service hmac codec) (RawCtxSourceSeal.sealInput input)).run before).run previous))) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1.1 = some (CborTransport.render
      (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList)) := by
  simp only [RawCtxSourceSeal.sealInput, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind] at supported
  rw [aead] at supported
  simp only [StateT.run_pure, pure_bind, ad, List.length_replicate, ite_true] at supported
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨digest, returned⟩ := hash_support hmac codec _ _ _ hashed called
  rw [returned] at continued
  simp only [simulateQ_spec_query] at continued
  dsimp only [RawCtxSourceSeal.aeadInput] at continued
  have fits : (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList).payload.length ≤ 100 := by
    simp only [RawCtxSourceSeal.frame, List.length_append, List.length_replicate, List.Vector.toList_length]
    omega
  rw [writer hmac codec _ fits] at continued
  simp only [StateT.run_pure, mem_support_pure_iff] at continued
  exact ⟨digest, by cases continued; rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.aead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.aead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.hash_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.hash_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.writer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.writer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.seal_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.seal_support
