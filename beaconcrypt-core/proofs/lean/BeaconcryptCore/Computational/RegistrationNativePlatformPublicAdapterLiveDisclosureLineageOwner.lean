-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions
/-! Whole-owner and arbitrary adaptive source schedules preserve their registration-root material positions under stateful primitive accounting and dynamic writing. Only the exact local source KDF response is used; opening and sealing return their actual outcomes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner
open RawCtxPositionedOwner (Positioned)
variable {S Metadata : Type}
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
variable (kdf : ∀ request before reply after,
  (reply, after) ∈ support ((impl (.inl request)).run before) →
  reply = RawCtxSourceHkdf.response source.crypto request)
variable (sendOrigin receiveOrigin : RatchetChain)

include kdf in
/-- Raw parser/admission rejection and every actual cached/future receive retain both directional source positions. -/
theorem raw (decode : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (invariant : Positioned source.crypto sendOrigin receiveOrigin before.owner.kernel) (primitive : S)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support
      (RawCtxWholeOwner.rawGame (impl ∘ₛ RawCtxMixedOwner.receiveAdapter) decode bytes before primitive)) :
    Positioned source.crypto sendOrigin receiveOrigin result.1.2.owner.kernel := by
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
        apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions.receive source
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
theorem send_owner (sender : U64) (plaintext : Pqxdh.Bytes)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (invariant : Positioned source.crypto sendOrigin receiveOrigin before.owner.kernel) (primitive : S)
    (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support (RawCtxSourceSend.sendGame (impl ∘ₛ RawCtxMixedOwner.sendAdapter)
      sender plaintext before primitive)) :
    Positioned source.crypto sendOrigin receiveOrigin result.1.2.owner.kernel := by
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
    apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions.send source
      ((impl ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter)
      _ sendOrigin receiveOrigin before.owner.kernel _ invariant primitive sealed
    · simpa only [QueryImpl.simulateQ_compose] using called
    · intro request current reply after actual
      apply kdf request current reply after
      simpa only [QueryImpl.apply_compose, RawCtxSourceSend.adapter,
        RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter,
        RawCtxMixedOwner.sendLift, simulateQ_spec_query] using actual

include kdf in
/-- Either actual mixed-owner operation preserves the complete original directional position/cache relation. -/
theorem step (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata × S)
    (invariant : Positioned source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : RawCtxMixedOwner.SourceSpec.Range query × (RawCtxWholeOwner.OwnerState Metadata × S))
    (supported : result ∈ support ((RawCtxMixedOwner.sourceImpl impl sender decode query).run before)) :
    Positioned source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel := by
  cases query with
  | inl plaintext =>
    change result ∈ support ((do
      let sent ← RawCtxSourceSend.sendGame (impl ∘ₛ RawCtxMixedOwner.sendAdapter) sender plaintext before.1 before.2
      pure (sent.1.1, (sent.1.2, sent.2))) : ProbComp _) at supported
    obtain ⟨sent, called, returned⟩ := mem_support_bind_peel _ _ supported
    rw [eq_of_mem_support_pure _ returned]
    exact send_owner source impl kdf sendOrigin receiveOrigin sender plaintext before.1 invariant before.2 sent called
  | inr bytes =>
    change result ∈ support ((do
      let opened ← RawCtxWholeOwner.rawGame (impl ∘ₛ RawCtxMixedOwner.receiveAdapter) decode bytes before.1 before.2
      pure (opened.1.1, (opened.1.2, opened.2))) : ProbComp _) at supported
    obtain ⟨opened, called, returned⟩ := mem_support_bind_peel _ _ supported
    rw [eq_of_mem_support_pure _ returned]
    exact raw source impl kdf sendOrigin receiveOrigin decode bytes before.1 invariant before.2 opened called

include kdf in
/-- Every actual adaptive interleaving of sends and raw receives preserves both established root origins and all source material positions. -/
theorem program {A : Type} (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec A)
    (before : RawCtxWholeOwner.OwnerState Metadata × S)
    (invariant : Positioned source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : A × (RawCtxWholeOwner.OwnerState Metadata × S))
    (supported : result ∈ support ((simulateQ (RawCtxMixedOwner.sourceImpl impl sender decode) work).run before)) :
    Positioned source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨reply, called, continued⟩ := supported
    exact ih reply.1 reply.2 (step source impl kdf sendOrigin receiveOrigin sender decode query before invariant reply called)
      result continued

include kdf in
/-- The same invariant holds on the literal native owner callback interpretation, before any state-pair reassociation or writer-log erasure. -/
theorem interpreted (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata) (primitive : S)
    (invariant : Positioned source.crypto sendOrigin receiveOrigin before.owner.kernel)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((RawCtxMixedOwner.ownerImpl sender decode query).run before)).run primitive)) :
    Positioned source.crypto sendOrigin receiveOrigin result.1.2.owner.kernel := by
  have represented := RawCtxMixedOwner.schedule_interpretation impl sender decode
    ((RawCtxMixedOwner.SourceSpec).query query : OracleComp RawCtxMixedOwner.SourceSpec _) before primitive
  simp only [simulateQ_spec_query] at represented
  rw [represented, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have preserved := step source impl kdf sendOrigin receiveOrigin sender decode query
    (before, primitive) invariant actual called
  have kernel : actual.2.1.owner.kernel = result.1.2.owner.kernel :=
    congrArg (fun output => output.1.2.owner.kernel) same
  exact kernel ▸ preserved

variable {I KemSK Reader Response P E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

private theorem native_kdf (request : SymmetricRatchetKdfRequest)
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
theorem current_step (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (invariant : Positioned setup.source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : RawCtxMixedOwner.SourceSpec.Range query ×
      (RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P)))
    (supported : result ∈ support ((RawCtxMixedOwner.sourceImpl
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
      sender decode query).run before)) :
    Positioned setup.source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel :=
  step setup.source (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
    (native_kdf setup codec reserve) sendOrigin receiveOrigin sender decode query before invariant result supported

/-- Every complete actual current-source adaptive owner execution retains its original root-relative material positions under the stateful writer and external platform. -/
theorem current_program {A : Type} (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec A)
    (before : RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (invariant : Positioned setup.source.crypto sendOrigin receiveOrigin before.1.owner.kernel)
    (result : A × (RawCtxWholeOwner.OwnerState Metadata × (RegistrationNativePlatformOrdinarySourceJournal.State × P)))
    (supported : result ∈ support ((simulateQ (RawCtxMixedOwner.sourceImpl
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
      sender decode) work).run before)) :
    Positioned setup.source.crypto sendOrigin receiveOrigin result.2.1.owner.kernel :=
  program setup.source (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
    (native_kdf setup codec reserve) sendOrigin receiveOrigin sender decode work before invariant result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.send_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.send_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.current_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.current_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.current_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.current_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOwner.interpreted
