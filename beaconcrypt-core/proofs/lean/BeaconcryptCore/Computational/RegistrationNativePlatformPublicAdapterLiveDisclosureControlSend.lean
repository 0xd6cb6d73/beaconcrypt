-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal
/-! Actual current source send liveness for the functional control retains the complete native primitive/cache/platform state. It derives nonempty ciphertext from the literal dynamic AEAD/commitment/writer computation. No successful-record callback or source-run equation is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal (service)
variable {Reader Response : Type}
abbrev Primitive := PqxdhRecordLiftWorld.Primitive × Unit

noncomputable def native (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    QueryImpl RawCtxSourceSeal.NativeSpec RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.M
  | .inl request => RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame (.inl request)
  | .inr query => service hmac codec query

noncomputable def implementation (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    QueryImpl (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) (StateT Primitive ProbComp) :=
  ((native hmac codec).flattenStateT ∘ₛ RawCtxSourceSeal.nativeAdapter) ∘ₛ RawCtxSourceSend.adapter

private theorem seal_lift (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    (native hmac codec).flattenStateT ∘ₛ RawCtxSourceSeal.sealLift = (service hmac codec).flattenStateT := by
  funext query before
  simp only [QueryImpl.apply_compose, RawCtxSourceSeal.sealLift, simulateQ_spec_query]
  rfl

/-- The full current source sealing callback is the same concrete three-leaf computation before its original optional API construction. -/
theorem sealing (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : SendSeal RawCtxSourceSend.SealContext) :
    implementation hmac codec (.inr pending) =
      (fun reply : Option Pqxdh.Bytes => reply.map (RawCtxSourceSend.encrypted (RawCtxSourceSend.arguments pending))) <$>
        simulateQ (service hmac codec).flattenStateT (RawCtxSourceSeal.sealInput (RawCtxSourceSend.arguments pending)) := by
  simp only [implementation, QueryImpl.apply_compose, RawCtxSourceSend.adapter,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query, RawCtxSourceSeal.nativeAdapter]
  rw [← QueryImpl.simulateQ_compose, seal_lift]

/-- Reassociation retains every actual dynamic platform effect and the entire source primitive state. -/
theorem seal_flat (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSend.SealInput) (ad : input.context.associatedData.length = 151)
    (small : input.context.plaintext.length ≤ 20) (before : Primitive)
    (result : Option Pqxdh.Bytes × Primitive)
    (supported : result ∈ support ((simulateQ (service hmac codec).flattenStateT (RawCtxSourceSeal.sealInput input)).run before)) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1 = some (CborTransport.render
      (RawCtxSourceSeal.frame input input.context.plaintext (List.replicate 16 0) digest.toList)) := by
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlSeal.seal_support hmac codec input ad small before.1 before.2 actual called

/-- Every reached actual source sealing continuation publishes an encrypted API value for this small control input. -/
theorem sealing_support (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : SendSeal RawCtxSourceSend.SealContext)
    (ad : pending.context.associatedData.length = 151) (small : pending.context.plaintext.length ≤ 20)
    (before : Primitive) (result : Option RawCtxSourceSend.Encrypted × Primitive)
    (supported : result ∈ support ((implementation hmac codec (.inr pending)).run before)) :
    ∃ message, result.1 = some message := by
  rw [sealing, StateT.run_map, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨digest, returned⟩ := seal_flat hmac codec (RawCtxSourceSend.arguments pending) ad small before actual called
  refine ⟨RawCtxSourceSend.encrypted (RawCtxSourceSend.arguments pending)
    (CborTransport.render (RawCtxSourceSeal.frame (RawCtxSourceSend.arguments pending)
      pending.context.plaintext (List.replicate 16 0) digest.toList)), ?_⟩
  change actual.1.map (RawCtxSourceSend.encrypted (RawCtxSourceSend.arguments pending)) = _
  rw [returned]
  rfl

/-- Every actual nonexhausted small source send publishes and advances exactly once; no seal-success assumption is supplied. -/
theorem send_support (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (ad : context.associatedData.length = 151) (small : context.plaintext.length ≤ 20)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted) × Primitive)
    (supported : result ∈ support ((simulateQ (implementation hmac codec) (RawCtxSourceSend.send kernel context)).run before)) :
    ∃ message, result.1.2 = some message ∧
      result.1.1.refined.control.send_sequence.val = kernel.refined.control.send_sequence.val + 1 := by
  obtain ⟨pending, response, afterKdf, _entry, originalContext, _input, _info, _kdf, sealed,
    _advanced, sequence, _receive, _cache, _chain, _slots⟩ :=
      RawCtxSourceSend.send_nonexhausted_support (implementation hmac codec) kernel context before available result supported
  obtain ⟨_step, _stepReply, fields⟩ := RawCtxSourceSend.resumeSend_fields pending response
  have kept : (RawCtxSourceSend.resumeSend pending response).context = context := by
    rw [fields, originalContext]
  obtain ⟨message, returned⟩ := sealing_support hmac codec (RawCtxSourceSend.resumeSend pending response)
    (by rw [kept]; exact ad) (by rw [kept]; exact small) afterKdf (result.1.2, result.2) sealed
  exact ⟨message, returned, sequence⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.seal_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.seal_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.sealing_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.sealing_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.send_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.send_support
