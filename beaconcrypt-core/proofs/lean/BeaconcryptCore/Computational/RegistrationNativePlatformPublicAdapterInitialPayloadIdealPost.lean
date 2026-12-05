-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx
import BeaconcryptCore.Refinement.AdapterSealJoinBytes
import BeaconcryptCore.Computational.RegistrationNativePlatformBoundPublication
/-! The actual post-seal source writer erases both retained application copies after its length check. Equal-length private alternatives give the identical writer request, signing/publication result and reached platform state for each coupled ciphertext, including every refusal or failure. Prefix joining issues the same actual allocator request and exposes only the public prefix and length. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost
open BeaconcryptCore.Refinement
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (payloadView)
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Both source-private copies are changed together; all source candidate, binding and ratchet fields stay literal. -/
def writeApplication (pending : registration.ServerRecordWrite) (application : Slice U8) : registration.ServerRecordWrite :=
  ⟨{ pending.state with application := application },
    RegistrationNativePlatformPublicAdapterInitialPayloadSource.writePlaintext pending.pending application⟩

omit [LawfulMonad m] in
/-- The actual source writer sees exactly the same request and produces the same source result for either equal-length private application. -/
theorem writer_source
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (left right : Slice U8) (same : left.length = right.length) :
    RegistrationNativePlatformServerRecord.fromWrite write (writeApplication pending left) =
      RegistrationNativePlatformServerRecord.fromWrite write (writeApplication pending right) := by
  unfold RegistrationNativePlatformServerRecord.fromWrite
  have requestSame : (writeApplication pending left).request = (writeApplication pending right).request := rfl
  rw [requestSame]
  apply congrArg (RegistrationNativePlatformServerRecord.continueWith (writeApplication pending right).request)
  funext request
  apply bind_congr
  intro result
  have resumeSame : ∀ reply, (writeApplication pending left).resume reply = (writeApplication pending right).resume reply := by
    intro reply
    exact RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_plaintext_equal_length pending.state.candidate pending.state.binding
      pending.pending left right (RegistrationNativePlatformPublicAdapterInitialPayloadSource.length_read_eq left right same) reply
  cases result with
  | fail error | div => rfl
  | ok reply => simp only [bind_tc_ok, resumeSame]

def application (post : Post) (bytes : Slice U8) : Post :=
  { post with state := { post.state with application := bytes }, context := { post.context with plaintext := bytes } }

omit [LawfulMonad m] in
/-- The current complete post-CTX record consumer is independent of the private application value once its public length and returned record agree. -/
theorem record_source
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (record : CtxRomRecord)
    (left right : Slice U8) (same : left.length = right.length) :
    fromRecord write ((application post left).pending placeholder) record =
      fromRecord write ((application post right).pending placeholder) record := by
  unfold fromRecord
  cases RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none => rfl
  | some pair =>
    exact writer_source write
      ⟨post.state, ⟨(post.pending placeholder).pending.seal, pair.1, pair.2, RegistrationAuthenticationShared.digestArray record.commit⟩⟩ left right same

omit [LawfulMonad m] in
/-- Complete actual signing and response writing, including metadata-sensitive receipt instrumentation, follow the same source post-record value. -/
theorem publication_source {Encoded : Type}
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (record : CtxRomRecord)
    (left right : Slice U8) (same : left.length = right.length) :
    (do let completed ← fromRecord write ((application post left).pending placeholder) record
        RegistrationNativePlatformBoundPublication.after sign encode completed) =
      (do let completed ← fromRecord write ((application post right).pending placeholder) record
          RegistrationNativePlatformBoundPublication.after sign encode completed) := by
  rw [record_source write post placeholder record left right same]

/-- The source byte conversion preserves exactly the same public prefix and length. -/
theorem view_map {Byte Other : Type} (convert : Byte → Other) (bytes : List Byte) :
    payloadView (bytes.map convert) = (bytes.length, (bytes.take 8).map convert) := by
  simp only [payloadView, List.length_map, List.map_take]

/-- Both initial prefix joins issue the same actual allocation call and retain its original P poststate on every failure branch. -/
theorem join_source {P E : Type}
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (header left right : Slice U8) (width : header.val.length = 8) (same : left.val.length = right.val.length)
    (capacity : Usize) (fits : header.val.length + left.val.length = capacity.val) (previous : P) :
    (fun result => ((Option.map (fun bytes : Slice U8 => payloadView bytes.val)) <$> result.1, result.2)) <$>
      ((AdapterSealJoinBytes.join allocation header left).run).run previous =
    (fun result => ((Option.map (fun bytes : Slice U8 => payloadView bytes.val)) <$> result.1, result.2)) <$>
      ((AdapterSealJoinBytes.join allocation header right).run).run previous := by
  rw [AdapterSealJoinBytes.shared_run allocation header left capacity fits,
    AdapterSealJoinBytes.shared_run allocation header right capacity (same ▸ fits)]
  simp only [Functor.map_map]
  apply congrArg (Functor.map · ((allocation (Slice.new U8) capacity).run previous))
  funext result
  cases result.1 with
  | fail error | div => rfl
  | ok reply => cases reply with
    | Err error => rfl
    | Ok success =>
      change ((.ok (some (payloadView (header.val ++ left.val))) : RustM _), result.2) =
        ((.ok (some (payloadView (header.val ++ right.val))) : RustM _), result.2)
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.prefixed_equal header.val left.val right.val width same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.writer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.writer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.view_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.view_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.join_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.join_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.publication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.publication_source
