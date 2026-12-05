-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureStamp
/-! Explicit Rust field views for the retained initial/record plaintext carriers. The byte mapper is applied only to the named plaintext/application coordinates; every displayed remaining coordinate is retained literally. These layouts do not choose a challenge site or identify whole inputs with application suffixes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- All nonapplication fields of the initial associated-data state are retained. -/
def serverAdView {L : Type} (project : Slice U8 → L) (before : registration.ServerAdHash) :=
  (before.candidate, before.binding, before.root, project before.application, before.input)

/-- The pending initial ratchet operation is retained beside the application view. -/
def serverKdfView {L : Type} (project : Slice U8 → L) (before : registration.ServerInitialKdf) :=
  (before.candidate, before.binding, project before.application, before.pending)

/-- Every original completed registration field remains beside the application view. -/
def serverRecordView {L : Type} (project : Slice U8 → L) (before : registration.ServerRecordState) :=
  (before.candidate, before.binding, project before.application)

/-- The separate optional prefix, associated data, identifiers and encoding remain literal. -/
def frameContextView {L : Type} (project : Slice U8 → L) (before : record_effects.SealFrameContext) :=
  (project before.plaintext, before.«prefix», before.associated_data, before.target_kid, before.sender_kid, before.encoding)

/-- A raw or separately prefixed plaintext request retains its exact constructor and prefix. -/
def plaintextRequestView {L : Type} (project : Slice U8 → L) :
    record_effects.SealPlaintextRequest → L ⊕ (Aeneas.Std.Array Aeneas.Std.U8 (8#usize) × L)
  | .Single bytes => .inl (project bytes)
  | .Prefixed header application => .inr (header, project application)

/-- The actual KDF entry, committed control, logical key, sequence and request are retained. -/
def sendKdfView {L : Type} (project : Slice U8 → L)
    (before : ratchet.concrete.SendKdf record_effects.SealFrameContext) :=
  (before.entry, frameContextView project before.context, before.committed_control,
    before.logical, before.sequence, before.request)

/-- The advanced native kernel and exact retained material are unchanged by the context view. -/
def sendSealView {L : Type} (project : Slice U8 → L)
    (before : ratchet.concrete.SendSeal record_effects.SealFrameContext) :=
  (before.advanced, frameContextView project before.context, before.logical, before.sequence, before.material)

/-- Both the initial state application and its pending context are mapped explicitly. -/
def initialSealView {L : Type} (project : Slice U8 → L) (before : registration.ServerInitialSeal) :=
  (serverRecordView project before.state, sendKdfView project before.pending.pending)

/-- Both the retained state application and pending seal context are mapped explicitly. -/
def recordAeadView {L : Type} (project : Slice U8 → L) (before : registration.ServerRecordAead) :=
  (serverRecordView project before.state, sendSealView project before.pending.«seal»)

/-- Ciphertext, tag and commitment transcript remain exact retained coordinates. -/
def recordCommitmentView {L : Type} (project : Slice U8 → L) (before : registration.ServerRecordCommitment) :=
  (serverRecordView project before.state, sendSealView project before.pending.«seal»,
    before.pending.ciphertext, before.pending.tag, before.pending.transcript)

/-- The original writer-stage ciphertext, tag and commitment remain literal. -/
def recordWriteView {L : Type} (project : Slice U8 → L) (before : registration.ServerRecordWrite) :=
  (serverRecordView project before.state, sendSealView project before.pending.«seal»,
    before.pending.ciphertext, before.pending.tag, before.pending.commitment)

/-- AEAD key, nonce and associated data are retained; only the explicit plaintext request is mapped. -/
def aeadRequestView {L : Type} (project : Slice U8 → L) (before : record_effects.AeadSealRequest) :=
  (before.key, before.nonce, before.associated_data, plaintextRequestView project before.plaintext)

/-- The peer completion lookup retains control, pin, consumed registration and key identifier. -/
def completionLookupView {L : Type} (project : Slice U8 → L) (before : peer.CompletionLookup) :=
  (before.control, before.pin, before.registration, project before.application, before.key_id)

/-- The completed native Beacon retains its binding, control and installed kernel. -/
def completedBeaconView {L : Type} (project : Slice U8 → L) (before : registration.CompletedBeacon) :=
  (before.control, before.binding, before.kernel, project before.application)

/-- The public frontend's completed application coordinate has its own explicit map. -/
def publicCompletedView {L : Type} (project : Slice U8 → L) (before : RegistrationBeaconSeed.PublicCompleted) :=
  (before.control, before.binding, project before.application)

/-- Record key and sequence metadata are retained together with the mapped opened plaintext. -/
def openedRecordView {A L : Type} (project : A → L) (before : record.OpenedRecord A) :=
  (project before.plaintext, before.key_id, before.seq)

/-- The opaque kernel, logical key, sequence and material slot remain unchanged. -/
def initialPendingView {Kernel L : Type} (project : Slice U8 → L)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) :=
  (serverRecordView project before.state, before.kernel, frameContextView project before.context,
    before.logical, before.sequence, before.material)

#guard_full_output_values initialPendingView includes [serverRecordView, frameContextView]
#guard_full_output_values aeadRequestView includes [plaintextRequestView]
#guard_full_output_values recordWriteView includes [serverRecordView, sendSealView]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.serverAdView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.serverAdView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.serverKdfView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.serverKdfView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.serverRecordView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.serverRecordView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.frameContextView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.frameContextView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.plaintextRequestView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.plaintextRequestView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendKdfView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendKdfView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendSealView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sendSealView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSealView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSealView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordAeadView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordAeadView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordCommitmentView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordCommitmentView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWriteView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWriteView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.aeadRequestView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.aeadRequestView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completionLookupView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completionLookupView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completedBeaconView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completedBeaconView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicCompletedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicCompletedView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openedRecordView' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.openedRecordView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPendingView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialPendingView
