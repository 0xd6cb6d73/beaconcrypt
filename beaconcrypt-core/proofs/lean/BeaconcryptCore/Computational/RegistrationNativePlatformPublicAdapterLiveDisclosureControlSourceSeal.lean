-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal
/-! Successful source prefix allocation and detached sealing for the one-byte application control. The original dispatcher, actual allocator and counted native AEAD stay in the supported World execution; only the local functional reply is exposed by these liveness facts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView converted)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (allocateJoin)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response Auxiliary : Type}
abbrev Base := StateT Unit ProbComp

def allocation : RegistrationNativePlatformSourceSeal.Allocation Unit Base :=
  RegistrationNativePlatformExtractedSdkBuildNormal.allocation allocateJoin

def joined (header : Std.Array U8 8#usize) (application : Slice U8) (one : application.val.length = 1) : Slice U8 :=
  ⟨header.val ++ application.val, by rw [List.length_append, header.property, one]; scalar_tac⟩

/-- The actual fixed-width control AEAD returns the source plaintext and its detached zero tag. -/
theorem encrypt (hmac : HmacSha512) (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (plaintext : Slice U8) (associated : Std.Array U8 151#usize) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSeal.encrypt (m := Base) (setup hmac).source () key nonce plaintext associated =
      pure (.ok (.Some (plaintext, Std.Array.repeat 16#usize 0#u8))) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSeal.encrypt RegistrationNativePlatformSourceSeal.detached
  change pure (AdapterSealNative.finish (.ok (match RegistrationRecordPrimitives.sealedBytes
      (some (TranscriptAuthParts.absSlice plaintext, List.replicate 16 0)) with
    | .None => .Err ()
    | .Some value => .Ok value))) = _
  simp only [RegistrationRecordPrimitives.sealedBytes, List.length_replicate, ↓reduceDIte,
    RegistrationRawSealBridge.opened_roundtrip]
  rfl

/-- The literal dynamic fixed-two join succeeds without replacing its allocator or source byte order. -/
theorem prefixed (hmac : HmacSha512) (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (associated : Std.Array U8 151#usize) (header : Std.Array U8 8#usize)
    (application : Slice U8) (one : application.val.length = 1) :
    RegistrationNativePlatformSourceSealLower.sealing (setup hmac).source keyView () allocation
      ⟨key, nonce, associated, .Prefixed header application⟩ =
      pure (.ok (.Some (joined header application one, Std.Array.repeat 16#usize 0#u8))) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.prefixed_source _ keyView converted]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal
  dsimp only
  rw [AdapterSealJoinBytes.join_run allocation header.to_slice application 9#usize
    (by simp only [Std.Array.to_slice, header.property, one]; rfl)]
  simp only [allocation, RegistrationNativePlatformExtractedSdkBuildNormal.allocation, allocateJoin,
    map_pure, pure_bind, RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext]
  exact encrypt hmac key nonce (joined header application one) associated

/-- Every supported actual counted source dispatcher outcome returns that exact successful seal; its full original World and platform poststate remain in the execution. -/
theorem source_prefixed (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (associated : Std.Array U8 151#usize)
    (header : Std.Array U8 8#usize) (application : Slice U8) (one : application.val.length = 1)
    (before : RegistrationWorldAgreement.State n Auxiliary) (previous : Unit)
    (result : (RustM AdapterSealNative.Output × RegistrationWorldAgreement.State n Auxiliary) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins
      (setup hmac) codec keyView () allocation ⟨key, nonce, associated, .Prefixed header application⟩).run before).run previous)) :
    result.1.1 = .ok (.Some (joined header application one, Std.Array.repeat 16#usize 0#u8)) := by
  have mapped : ((result.1.1, RegistrationServerRecordWorldSource.project result.1.2), result.2) ∈ support
      ((Prod.map id RegistrationServerRecordWorldSource.project <$>
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins
          (setup hmac) codec keyView () allocation ⟨key, nonce, associated, .Prefixed header application⟩).run before).run previous) := by
    rw [StateT.run_map, support_map]
    exact ⟨result, supported, rfl⟩
  rw [RegistrationNativePlatformSourceSealLower.source, prefixed hmac key nonce associated header application one] at mapped
  simp only [map_pure, StateT.run_pure, mem_support_pure_iff] at mapped
  exact congrArg (fun output => output.1.1) mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.encrypt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.prefixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.prefixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.source_prefixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.source_prefixed
