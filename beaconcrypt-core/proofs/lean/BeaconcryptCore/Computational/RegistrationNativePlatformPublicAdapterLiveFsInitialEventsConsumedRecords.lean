-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedKernel
/-! Every actual ordinary send or receive preserves absence of the already consumed first receive key, including rollback, rejection and look-ahead. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open RawCtxReceiveConsumption

theorem ordinary_step_consumed {Metadata Auxiliary : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (sendOrigin receiveOrigin : RatchetChain) (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (state : RawCtxWholeOwner.OwnerState Metadata × RawCtxSharedPrimitive.SharedState Auxiliary)
    (invariant : ConsumedRefines source.crypto sendOrigin receiveOrigin state.1.owner.kernel [0])
    (result : RawCtxMixedOwner.SourceSpec.Range query ×
      (RawCtxWholeOwner.OwnerState Metadata × RawCtxSharedPrimitive.SharedState Auxiliary))
    (present : result ∈ support ((RawCtxMixedOwner.sourceImpl
      (RawCtxMixedShared.sharedImpl source.crypto writer (RawCtxSourceHkdf.kdfImpl source)) sender decode query).run state)) :
    ConsumedRefines source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel [0] := by
  cases query with
  | inl plaintext =>
    change result ∈ support ((do
      let sent ← RawCtxSourceSend.sendGame (sendNative source writer) sender plaintext state.1 state.2
      pure (sent.1.1, (sent.1.2, sent.2))) : ProbComp _) at present
    obtain ⟨sent, hsent, returned⟩ := mem_support_bind_peel _ _ present
    have equal := eq_of_mem_support_pure _ returned
    subst result
    exact send_spent source writer sendOrigin receiveOrigin [0] sender plaintext state.1 invariant state.2 sent hsent
  | inr raw =>
    simp only [RawCtxMixedOwner.sourceImpl, shared_receiveNative] at present
    change result ∈ support ((do
      let received ← RawCtxWholeOwner.rawGame (receiveNative source) decode raw state.1 state.2
      pure (received.1.1, (received.1.2, received.2))) : ProbComp _) at present
    obtain ⟨received, hreceived, returned⟩ := mem_support_bind_peel _ _ present
    have equal := eq_of_mem_support_pure _ returned
    subst result
    have kept := raw_spent source sendOrigin receiveOrigin [0] decode raw state.1 invariant state.2 received hreceived
    apply consumed_zero_of_mem source.crypto sendOrigin receiveOrigin received.1.2.owner.kernel
      (recordReply received.1.1 [0]) kept
    cases received.1.1 <;> simp [recordReply]

/-- An arbitrary adaptive owner record program preserves the concrete consumed first receive position. -/
theorem ordinary_program_consumed {Metadata Auxiliary Value : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (sendOrigin receiveOrigin : RatchetChain) (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec Value)
    (state : RawCtxWholeOwner.OwnerState Metadata × RawCtxSharedPrimitive.SharedState Auxiliary)
    (invariant : ConsumedRefines source.crypto sendOrigin receiveOrigin state.1.owner.kernel [0])
    (result : Value × (RawCtxWholeOwner.OwnerState Metadata × RawCtxSharedPrimitive.SharedState Auxiliary))
    (present : result ∈ support ((simulateQ (RawCtxMixedOwner.sourceImpl
      (RawCtxMixedShared.sharedImpl source.crypto writer (RawCtxSourceHkdf.kdfImpl source)) sender decode) work).run state)) :
    ConsumedRefines source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel [0] := by
  induction work using OracleComp.inductionOn generalizing state result with
  | pure value => simpa using present ▸ invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at present
    obtain ⟨reply, hreply, htail⟩ := present
    exact ih reply.1 reply.2
      (ordinary_step_consumed source writer sendOrigin receiveOrigin sender decode query state invariant reply hreply)
      result htail

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.ordinary_step_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.ordinary_step_consumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.ordinary_program_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.ordinary_program_consumed
