-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedDynamic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner
/-! Complete actual owner send/raw callbacks retain the already consumed first receive position under dynamic primitive and platform effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open RawCtxReceiveConsumption

abbrev FirstConsumed (c : Pqxdh.Crypto) (sendOrigin receiveOrigin : RatchetChain)
    (entry : ConcreteRatchetKernel) := ConsumedRefines c sendOrigin receiveOrigin entry [0]

private theorem receive_zero {S Context Plaintext : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (kdf : ∀ request before reply after,
      (reply, after) ∈ support ((impl (.inl request)).run before) →
      reply = RawCtxSourceHkdf.response source.crypto request)
    (sendOrigin receiveOrigin : RatchetChain) (entry : ConcreteRatchetKernel) (target : U64) (context : Context)
    (invariant : FirstConsumed source.crypto sendOrigin receiveOrigin entry) (before : S)
    (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.receive entry target context)).run before)) :
    FirstConsumed source.crypto sendOrigin receiveOrigin result.1.1 := by
  apply consumed_zero_of_mem source.crypto sendOrigin receiveOrigin result.1.1
    (recordSpent target result.1.2 [0])
    (dynamic_receive_spent source impl kdf sendOrigin receiveOrigin [0] entry target context invariant before result supported)
  cases result.1.2 <;> simp [recordSpent]

variable {S Metadata : Type}
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
variable (kdf : ∀ request before reply after,
  (reply, after) ∈ support ((impl (.inl request)).run before) →
  reply = RawCtxSourceHkdf.response source.crypto request)
variable (sendOrigin receiveOrigin : RatchetChain)

include kdf in
/-- Raw parser/admission rejection and every actual cached/future receive retain both directional source positions. -/
theorem owner_raw_zero (decode : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (invariant : FirstConsumed source.crypto sendOrigin receiveOrigin before.owner.kernel) (primitive : S)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support
      (RawCtxWholeOwner.rawGame (impl ∘ₛ RawCtxMixedOwner.receiveAdapter) decode bytes before primitive)) :
    FirstConsumed source.crypto sendOrigin receiveOrigin result.1.2.owner.kernel := by
  unfold RawCtxWholeOwner.rawGame RawCtxWholeOwner.rawReceive StateT.run at supported
  split at supported
  · change result ∈ support ((simulateQ (impl ∘ₛ RawCtxMixedOwner.receiveAdapter)
        (pure (RawCtxWholeOwner.publish before (before.owner.kernel, .None)))).run primitive) at supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  · split at supported
    · change result ∈ support ((simulateQ (impl ∘ₛ RawCtxMixedOwner.receiveAdapter)
          (pure (RawCtxWholeOwner.publish before (before.owner.kernel, .None)))).run primitive) at supported
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      exact invariant
    · unfold StateT.run at supported
      split at supported
      · rw [simulateQ_bind] at supported
        change result ∈ support (StateT.run _ primitive) at supported
        simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff,
          mem_support_pure_iff] at supported
        obtain ⟨opened, called, rfl⟩ := supported
        apply receive_zero source
          ((impl ∘ₛ RawCtxMixedOwner.receiveAdapter) ∘ₛ RawCtxWholeOwner.adapter)
          _ sendOrigin receiveOrigin before.owner.kernel _ _ invariant primitive opened
        · simpa only [QueryImpl.simulateQ_compose] using called
        · intro request current reply after actual
          apply kdf request current reply after
          simpa only [QueryImpl.apply_compose, RawCtxWholeOwner.adapter,
            RawCtxMixedOwner.receiveAdapter, RawCtxSourceOpen.nativeAdapter,
            RawCtxMixedOwner.receiveLift, simulateQ_spec_query] using actual
      · change result ∈ support ((simulateQ (impl ∘ₛ RawCtxMixedOwner.receiveAdapter)
            (pure (RawCtxWholeOwner.publish before (before.owner.kernel, .None)))).run primitive) at supported
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
        subst result
        exact invariant

include kdf in
/-- Empty input, counter exhaustion, optional source refusal and successful writing all retain the same registration-root send stream. -/
theorem owner_send_zero (sender : U64) (plaintext : Pqxdh.Bytes)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (invariant : FirstConsumed source.crypto sendOrigin receiveOrigin before.owner.kernel) (primitive : S)
    (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support (RawCtxSourceSend.sendGame (impl ∘ₛ RawCtxMixedOwner.sendAdapter)
      sender plaintext before primitive)) :
    FirstConsumed source.crypto sendOrigin receiveOrigin result.1.2.owner.kernel := by
  unfold RawCtxSourceSend.sendGame RawCtxSourceSend.sendOwner StateT.run at supported
  split at supported
  · change result ∈ support ((simulateQ (impl ∘ₛ RawCtxMixedOwner.sendAdapter)
      (pure (none, before))).run primitive) at supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  · change result ∈ support ((simulateQ (impl ∘ₛ RawCtxMixedOwner.sendAdapter) (do
      let sealed ← simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send before.owner.kernel {
        plaintext := plaintext, targetId := before.owner.expectedSender,
        senderId := sender, associatedData := before.owner.associatedData })
      pure (sealed.2, { before with owner := { before.owner with kernel := sealed.1 } }))).run primitive) at supported
    rw [simulateQ_bind] at supported
    change result ∈ support (StateT.run _ primitive) at supported
    simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff,
      mem_support_pure_iff] at supported
    obtain ⟨sealed, called, rfl⟩ := supported
    apply dynamic_send_spent source
      ((impl ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter)
      _ sendOrigin receiveOrigin [0] before.owner.kernel _ invariant primitive sealed
    · simpa only [QueryImpl.simulateQ_compose] using called
    · intro request current reply after actual
      apply kdf request current reply after
      simpa only [QueryImpl.apply_compose, RawCtxSourceSend.adapter,
        RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter,
        RawCtxMixedOwner.sendLift, simulateQ_spec_query] using actual

include kdf in
/-- Either actual mixed-owner operation preserves the complete original directional position/cache relation. -/
theorem owner_step_zero (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata × S)
    (invariant : FirstConsumed source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : RawCtxMixedOwner.SourceSpec.Range query × (RawCtxWholeOwner.OwnerState Metadata × S))
    (supported : result ∈ support ((RawCtxMixedOwner.sourceImpl impl sender decode query).run before)) :
    FirstConsumed source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel := by
  cases query with
  | inl plaintext =>
    change result ∈ support ((do
      let sent ← RawCtxSourceSend.sendGame (impl ∘ₛ RawCtxMixedOwner.sendAdapter) sender plaintext before.1 before.2
      pure (sent.1.1, (sent.1.2, sent.2))) : ProbComp _) at supported
    obtain ⟨sent, called, returned⟩ := mem_support_bind_peel _ _ supported
    rw [eq_of_mem_support_pure _ returned]
    exact owner_send_zero source impl kdf sendOrigin receiveOrigin sender plaintext before.1 invariant before.2 sent called
  | inr bytes =>
    change result ∈ support ((do
      let opened ← RawCtxWholeOwner.rawGame (impl ∘ₛ RawCtxMixedOwner.receiveAdapter) decode bytes before.1 before.2
      pure (opened.1.1, (opened.1.2, opened.2))) : ProbComp _) at supported
    obtain ⟨opened, called, returned⟩ := mem_support_bind_peel _ _ supported
    rw [eq_of_mem_support_pure _ returned]
    exact owner_raw_zero source impl kdf sendOrigin receiveOrigin decode bytes before.1 invariant before.2 opened called

include kdf in
/-- Every actual adaptive interleaving of sends and owner_raw_zero receives preserves both established root origins and all source material positions. -/
theorem owner_program_zero {A : Type} (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec A)
    (before : RawCtxWholeOwner.OwnerState Metadata × S)
    (invariant : FirstConsumed source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : A × (RawCtxWholeOwner.OwnerState Metadata × S))
    (supported : result ∈ support ((simulateQ (RawCtxMixedOwner.sourceImpl impl sender decode) work).run before)) :
    FirstConsumed source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨reply, called, continued⟩ := supported
    exact ih reply.1 reply.2 (owner_step_zero source impl kdf sendOrigin receiveOrigin sender decode query before invariant reply called)
      result continued

include kdf in
/-- The same invariant holds on the literal native owner callback interpretation, before any state-pair reassociation or writer-log erasure. -/
theorem owner_interpreted_zero (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata) (primitive : S)
    (invariant : FirstConsumed source.crypto sendOrigin receiveOrigin before.owner.kernel)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((RawCtxMixedOwner.ownerImpl sender decode query).run before)).run primitive)) :
    FirstConsumed source.crypto sendOrigin receiveOrigin result.1.2.owner.kernel := by
  have represented := RawCtxMixedOwner.schedule_interpretation impl sender decode
    ((RawCtxMixedOwner.SourceSpec).query query : OracleComp RawCtxMixedOwner.SourceSpec _) before primitive
  simp only [simulateQ_spec_query] at represented
  rw [represented, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have preserved := owner_step_zero source impl kdf sendOrigin receiveOrigin sender decode query
    (before, primitive) invariant actual called
  have kernel : actual.2.1.owner.kernel = result.1.2.owner.kernel :=
    congrArg (fun output => output.1.2.owner.kernel) same
  exact kernel ▸ preserved

variable {I KemSK Reader Response P E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

private theorem owner_native_kdf (request : SymmetricRatchetKdfRequest)
    (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (reply : RatchetKdfResponse) (after : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (supported : (reply, after) ∈ support
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
        (.inl request)).run before)) :
    reply = RawCtxSourceHkdf.response setup.source.crypto request := by
  change (reply, after) ∈ support ((fun result => (result.1.1, result.1.2, result.2)) <$>
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve)
      (.inl request)).run before.1).run before.2) at supported
  rw [support_map] at supported
  obtain ⟨⟨⟨actual, stored⟩, external⟩, called, same⟩ := supported
  have returned : actual = reply := congrArg Prod.fst same
  rw [← returned]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.kdf_reply
    setup codec reserve request before.1 stored before.2 external actual called

/-- The actual current primitive backend preserves all owner material positions on every source callback. -/
theorem current_owner_step_zero (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (invariant : FirstConsumed setup.source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : RawCtxMixedOwner.SourceSpec.Range query ×
      (RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P)))
    (supported : result ∈ support ((RawCtxMixedOwner.sourceImpl
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
      sender decode query).run before)) :
    FirstConsumed setup.source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel :=
  owner_step_zero setup.source (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
    (owner_native_kdf setup codec reserve) sendOrigin receiveOrigin sender decode query before invariant result supported

/-- Every complete actual current-source adaptive owner execution retains its original root-relative material positions under the stateful writer and external platform. -/
theorem current_owner_program_zero {A : Type} (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec A)
    (before : RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (invariant : FirstConsumed setup.source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : A × (RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P)))
    (supported : result ∈ support ((simulateQ (RawCtxMixedOwner.sourceImpl
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
      sender decode) work).run before)) :
    FirstConsumed setup.source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel :=
  owner_program_zero setup.source (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
    (owner_native_kdf setup codec reserve) sendOrigin receiveOrigin sender decode work before invariant result supported


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.FirstConsumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.FirstConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_raw_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_raw_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_send_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_send_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_step_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_step_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_program_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_program_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_interpreted_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.owner_interpreted_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_owner_step_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_owner_step_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_owner_program_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_owner_program_zero
