-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver
import BeaconcryptCore.Refinement.NativeRecordWrapper
import BeaconcryptCore.Computational.RawCtxSourceOpen
import BeaconcryptCore.Computational.RegistrationBeaconRecordExecutor
import BeaconcryptCore.Refinement.RegistrationInputs
/-! Actual initial-record receive primitives and consumed kernel connect to the same typed CTX opening. Getter and parsed-payload facts are source-local receipts; no successful Finish or whole-method equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen
open BeaconcryptCore.Refinement
open CtxRomAuth

def key (material :ratchet.RatchetMaterial) :CtxKey :=⟨absBytes material.key.bytes,by simp [absBytes]⟩
def nonce (material :ratchet.RatchetMaterial) :CtxNonce :=⟨absBytes material.nonce.bytes,by simp [absBytes]⟩
def context (opening :ratchet.concrete.ReceiveOpen record.OpenFrameContext) (sequence :U64) :CtxRecordContext :=
  ⟨⟨absBytes opening.context.associated_data,sequence.val,opening.context.sender_kid.val⟩,
    by simp [absBytes],sequence.bv.isLt,opening.context.sender_kid.bv.isLt⟩

def primitives (crypto :Pqxdh.Crypto) (erased :Std.Array U8 227#usize) :
    NativeRecordWrapper.Primitives (OracleComp CtxRO) (Slice U8) CtxDigest where
  hash bytes:=some <$>CtxRO.query ((),absBytes bytes)
  erase _:=pure erased
  compare digest supplied:=pure (decide (digest.toList=absBytes supplied))
  aead request:=pure (RegistrationAuthenticationShared.openedBytes
    (RawCtxSourceOpen.baseOpen crypto (RegistrationRecordPrimitives.openInput request)))

/-- The literal source driver, including consumed kernel and transcript erasure, uses the same typed CTX opening at a source-admitted protected record. -/
theorem driver_typed (crypto :Pqxdh.Crypto) (erased :Std.Array U8 227#usize)
    (opening :ratchet.concrete.ReceiveOpen record.OpenFrameContext)
    (material :ratchet.RatchetMaterial) (sequence :U64) (record :CtxRomRecord)
    (selected :ratchet.concrete.ReceiveOpen.material opening=.ok (.Some material))
    (sequenced :ratchet.concrete.ReceiveOpen.sequence opening=.ok sequence)
    (body :TranscriptAuthParts.absSlice opening.context.base_ciphertext=record.body++record.tag)
    (tag :absBytes opening.context.tag=record.tag)
    (commitment :absBytes opening.context.commitment=record.commit.toList) :
    NativeRecordWrapper.driverRun (primitives crypto erased) opening=
      (do
        let opened←RawCtxSourceOpen.typedOpen crypto (key material) (nonce material) (context opening sequence) record
        pure (ratchet.concrete.ReceiveOpen.finish opening
          (match RegistrationAuthenticationShared.openedBytes opened with
          | .None=>.None
          | .Some plaintext=>.Some (⟨plaintext,opening.context.sender_kid,sequence⟩ :beaconcrypt_core.record.OpenedRecord (Slice U8))))) :=by
  rw [NativeRecordWrapper.driver_source]
  simp only [NativeRecordWrapper.sourceRun,selected,sequenced,RawCtxInterpretedOpening.bindResult]
  rw [CommitmentSurface.productionInput_spec ⟨material.key.bytes,material.nonce.bytes,opening.context.associated_data,opening.context.tag,sequence,opening.context.sender_kid⟩]
  simp only [primitives,bind_map_left,pure_bind,
    NativeRecordWrapper.compareReply]
  have inputEq:absBytes (CommitmentSurface.productionInput
      ⟨material.key.bytes,material.nonce.bytes,opening.context.associated_data,opening.context.tag,sequence,opening.context.sender_kid⟩)=
      outerInput (key material) (nonce material) (context opening sequence) record.tag:=by
    rw [CommitmentSurface.productionInput_abs]
    change Pqxdh.ctxPreimage _ _ (absBytes opening.context.tag)=Pqxdh.ctxPreimage _ _ record.tag
    rw [tag]
    rfl
  rw [inputEq]
  simp only [RawCtxSourceOpen.typedOpen,bind_assoc,pure_bind]
  apply bind_congr
  intro digest
  have compared:(digest.toList=absBytes opening.context.commitment)↔record.commit=digest:=by
    rw [commitment]
    constructor
    · intro same;exact (Subtype.ext same).symm
    · intro same;cases same;rfl
  simp only [decide_eq_true_eq,compared]
  have opened:RawCtxSourceOpen.baseOpen crypto (RegistrationRecordPrimitives.openInput
      ⟨material.key.bytes,material.nonce.bytes,opening.context.base_ciphertext,opening.context.associated_data⟩)=
      crypto.aeadOpen (key material).toList (nonce material).toList (context opening sequence).ad.bytes record.body record.tag:=by
    change RawCtxSourceOpen.baseOpen crypto ⟨_,_,_,TranscriptAuthParts.absSlice opening.context.base_ciphertext⟩=_
    rw [body]
    exact RawCtxSourceOpen.baseOpen_combined crypto _ _ _ record.body record.tag record.tagLength
  rw [opened]
  by_cases matched:record.commit=digest
  · simp only [matched,ite_true]
    congr 3
    cases RegistrationAuthenticationShared.openedBytes (crypto.aeadOpen (key material).toList (nonce material).toList
      (context opening sequence).ad.bytes record.body record.tag) <;> rfl
  · simp only [matched,ite_false,RegistrationAuthenticationShared.openedBytes]


def recordHandler (crypto :Pqxdh.Crypto) :QueryImpl RegistrationRecordPrimitives.Spec (OracleComp CtxRO)
  | .hash transcript=> (fun digest=>.Some (RegistrationAuthenticationShared.digestArray digest)) <$>
      CtxRO.query ((),absBytes transcript.bytes)
  | .openAead request=>pure (RegistrationAuthenticationShared.openedBytes
      (RawCtxSourceOpen.baseOpen crypto (RegistrationRecordPrimitives.openInput request)))
  | .adHash request => (fun digest => .Some (RegistrationAuthenticationShared.digestArray digest)) <$>
      CtxRO.query ((), RegistrationInputs.hashBytes request)
  | .rootKdf _ | .initialKdf _ | .ratchetKdf _ | .seal _ | .write _=>pure .None

/-- This is the literal source continuation of a current registration receive KDF that reached an opening capability. -/
def sourceOpening (crypto :Pqxdh.Crypto) (agreement :agreement.BeaconAgreement)
    (opening :ratchet.concrete.ReceiveOpen record.OpenFrameContext) :OracleComp CtxRO (RustM RegistrationBeaconRecordExecutor.Result) :=
  simulateQ (recordHandler crypto)
    (RegistrationBeaconRecordExecutor.continueWith
      (do
        let effect←record_effects.normalize_receive (.ReceiveOpenRequested opening)
        registration.normalize_beacon_open agreement effect)
      (fun result=>match result with
        | .Err aborted=>pure (.ok (.Err aborted))
        | .Ok phase=>RegistrationBeaconRecordExecutor.program phase))

private theorem commitment_yes (agreement :agreement.BeaconAgreement)
    (opening :ratchet.concrete.ReceiveOpen record.OpenFrameContext) (transcript :commitment.CommitmentTranscript) :
    registration.BeaconRecordCommitment.resume ⟨agreement,⟨⟨opening,transcript⟩⟩⟩ true=
      .ok (.Ok (.AeadRequested ⟨agreement,⟨⟨opening⟩⟩⟩)) :=rfl

private theorem commitment_no (agreement :agreement.BeaconAgreement)
    (opening :ratchet.concrete.ReceiveOpen record.OpenFrameContext) (transcript :commitment.CommitmentTranscript) :
    registration.BeaconRecordCommitment.resume ⟨agreement,⟨⟨opening,transcript⟩⟩⟩ false=
      .ok (.Err ⟨agreement.candidate.server_binding.identity_key_id⟩) :=rfl

/-- Corrected source registration completion consumes the same CTX opening and retains its complete actual final admission and kernel. -/
theorem sourceOpening_typed (crypto :Pqxdh.Crypto)
    (agreement :agreement.BeaconAgreement) (opening :ratchet.concrete.ReceiveOpen record.OpenFrameContext)
    (material :ratchet.RatchetMaterial) (sequence :U64) (record :CtxRomRecord)
    (selected :ratchet.concrete.ReceiveOpen.material opening=.ok (.Some material))
    (sequenced :ratchet.concrete.ReceiveOpen.sequence opening=.ok sequence)
    (body :TranscriptAuthParts.absSlice opening.context.base_ciphertext=record.body++record.tag)
    (tag :absBytes opening.context.tag=record.tag)
    (commitment :absBytes opening.context.commitment=record.commit.toList) :
    sourceOpening crypto agreement opening=
      (do
        let opened←RawCtxSourceOpen.typedOpen crypto (key material) (nonce material) (context opening sequence) record
        pure (registration.BeaconRecordAead.finish ⟨agreement,⟨⟨opening⟩⟩⟩
          (RegistrationAuthenticationShared.openedBytes opened))) :=by
  rw [sourceOpening]
  simp only [record_effects.normalize_receive,NativeRecordWrapper.begin_selected opening material sequence selected sequenced,
    bind_tc_ok,registration.normalize_beacon_open,RegistrationBeaconRecordExecutor.continueWith]
  rw [RegistrationBeaconRecordExecutor.program.eq_def]
  simp only [registration.BeaconRecordCommitment.transcript,record_effects.RecordReceiveCommitment.transcript,
    beaconcrypt_core.record.OpenCommitment.impl.transcript,RegistrationBeaconRecordExecutor.continueWith,
    simulateQ_bind,simulateQ_spec_query,recordHandler,bind_map_left]
  have inputEq:absBytes (CommitmentSurface.productionInput (NativeRecordWrapper.selectedFields opening material sequence))=
      outerInput (key material) (nonce material) (context opening sequence) record.tag:=by
    rw [CommitmentSurface.productionInput_abs]
    change Pqxdh.ctxPreimage _ _ (absBytes opening.context.tag)=Pqxdh.ctxPreimage _ _ record.tag
    rw [tag]
    rfl
  rw [inputEq]
  simp only [RawCtxSourceOpen.typedOpen,bind_assoc,pure_bind]
  apply bind_congr
  intro digest
  simp only [registration.BeaconRecordCommitment.supplied_commitment,
    record_effects.RecordReceiveCommitment.supplied_commitment,
    beaconcrypt_core.record.OpenCommitment.supplied_commitment,ratchet.concrete.ReceiveOpen.impl.context,
    bind_tc_ok,RegistrationBeaconRecordExecutor.commitmentMatches]
  have compared:decide (digest.toList=absBytes opening.context.commitment)=decide (record.commit=digest):=by
    rw [commitment]
    congr 1
    apply propext
    constructor
    · intro same;exact (Subtype.ext same).symm
    · intro same;cases same;rfl
  rw [RegistrationAuthenticationShared.digest_array_bytes,compared]
  by_cases matched:record.commit=digest
  · have chosen:decide (record.commit=digest)=true:=by simp [matched]
    rw [chosen,ite_eq_left matched]
    rw [commitment_yes]
    dsimp only
    rw [RegistrationBeaconRecordExecutor.program.eq_def]
    simp only [registration.BeaconRecordAead.request,record_effects.RecordReceiveAead.request,
      NativeRecordWrapper.request_selected ⟨opening⟩ material selected,
      RegistrationBeaconRecordExecutor.continueWith,simulateQ_bind,simulateQ_spec_query,
      recordHandler,simulateQ_pure,pure_bind]
    have opened:RawCtxSourceOpen.baseOpen crypto (RegistrationRecordPrimitives.openInput
        ⟨material.key.bytes,material.nonce.bytes,opening.context.base_ciphertext,opening.context.associated_data⟩)=
        crypto.aeadOpen (key material).toList (nonce material).toList (context opening sequence).ad.bytes record.body record.tag:=by
      change RawCtxSourceOpen.baseOpen crypto ⟨_,_,_,TranscriptAuthParts.absSlice opening.context.base_ciphertext⟩=_
      rw [body]
      exact RawCtxSourceOpen.baseOpen_combined crypto _ _ _ record.body record.tag record.tagLength
    rw [opened]
  · have chosen:decide (record.commit=digest)=false:=by simp [matched]
    rw [chosen,ite_eq_right matched]
    rw [commitment_no]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen.driver_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen.driver_typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen.sourceOpening_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpen.sourceOpening_typed
