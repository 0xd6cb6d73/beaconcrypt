-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend
/-! Current stored-owner source control wiring uses the actual mixed native backend and complete owner prelude. Complete native state and dynamic writer effects are retained. This prepares actual initialized traffic; it is not itself a positive freshness or security assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
variable {Reader Response Metadata : Type}

noncomputable def backend (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :=
  (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT

private theorem native_lift (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    backend hmac codec ∘ₛ RawCtxMixedOwner.sendLift =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.native hmac codec).flattenStateT := by
  funext query before
  rcases query with request | (input | (bytes | frame))
  all_goals simp only [QueryImpl.apply_compose, RawCtxMixedOwner.sendLift, simulateQ_spec_query]
  all_goals rfl

private theorem compose_assoc {J K L : Type} {left : OracleSpec J} {middle : OracleSpec K} {right : OracleSpec L}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl right m) (first : QueryImpl middle (OracleComp right))
    (second : QueryImpl left (OracleComp middle)) :
    implementation ∘ₛ (first ∘ₛ second) = (implementation ∘ₛ first) ∘ₛ second := by
  funext query
  simp only [QueryImpl.apply_compose]
  rw [QueryImpl.simulateQ_compose]

/-- The actual current mixed send backend is the literal source send controller used by the control's liveness proof. -/
theorem send_callback (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    (backend hmac codec ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.implementation hmac codec := by
  rw [RawCtxMixedOwner.sendAdapter, compose_assoc, native_lift]
  rfl

/-- The complete actual source owner publishes a small nonempty send and advances its real kernel, preserving stored routing and raw-attempt fields. -/
theorem owner_support (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxWholeOwner.OwnerState Metadata) (nonempty : plaintext.isEmpty = false)
    (ad : owner.owner.associatedData.length = 151) (small : plaintext.length ≤ 20)
    (available : owner.owner.kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (before : Primitive) (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      ((RawCtxMixedOwner.ownerImpl sender read (.inl plaintext)).run owner)).run before)) :
    ∃ message, result.1.1 = some message ∧
      result.1.2.owner.kernel.refined.control.send_sequence.val = owner.owner.kernel.refined.control.send_sequence.val + 1 ∧
      result.1.2.owner.expectedSender = owner.owner.expectedSender ∧
      result.1.2.owner.associatedData = owner.owner.associatedData ∧
      result.1.2.rawAttempts = owner.rawAttempts := by
  let context : RawCtxSourceSend.SealContext := ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩
  change result ∈ support ((simulateQ (backend hmac codec)
    (simulateQ RawCtxMixedOwner.sendAdapter ((RawCtxSourceSend.sendOwner sender plaintext).run owner))).run before) at supported
  rw [← QueryImpl.simulateQ_compose] at supported
  unfold RawCtxSourceSend.sendOwner at supported
  dsimp only [StateT.run] at supported
  simp only [nonempty, Bool.false_eq_true, ite_false] at supported
  change result ∈ support ((simulateQ (backend hmac codec ∘ₛ RawCtxMixedOwner.sendAdapter) (do
    let sent ← simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send owner.owner.kernel context)
    pure (sent.2, {owner with owner := {owner.owner with kernel := sent.1}}))).run before) at supported
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨sent, called, same⟩ := supported
  rw [← QueryImpl.simulateQ_compose, send_callback] at called
  obtain ⟨message, returned, sequence⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend.send_support
    hmac codec owner.owner.kernel context ad small available before sent called
  cases same
  exact ⟨message, returned, sequence, rfl, rfl, rfl⟩

private theorem logged_support {S X : Type}
    (implementation : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (work : OracleComp RawCtxMixedOwner.NativeSpec X) (before : S)
    (result : (X × List PqxdhDeploymentNative.Frame) × S)
    (supported : result ∈ support ((simulateQ implementation (PqxdhDeploymentNative.logged work)).run before)) :
    (result.1.1, result.2) ∈ support ((simulateQ implementation work).run before) := by
  have erased := congrArg (fun program => (simulateQ implementation program).run before)
    (PqxdhDeploymentNative.logged_forget work [])
  simp only [simulateQ_map, StateT.run_map] at erased
  rw [← erased, support_map]
  exact ⟨result, supported, rfl⟩

/-- The literal attempted-frame journal retains the same successful source owner result and complete actual poststate. -/
theorem owner_logged (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxWholeOwner.OwnerState Metadata) (nonempty : plaintext.isEmpty = false)
    (ad : owner.owner.associatedData.length = 151) (small : plaintext.length ≤ 20)
    (available : owner.owner.kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec) (PqxdhDeploymentNative.logged
      ((RawCtxMixedOwner.ownerImpl sender read (.inl plaintext)).run owner))).run before)) :
    ∃ message, result.1.1.1 = some message ∧
      result.1.1.2.owner.kernel.refined.control.send_sequence.val = owner.owner.kernel.refined.control.send_sequence.val + 1 ∧
      result.1.1.2.owner.expectedSender = owner.owner.expectedSender ∧
      result.1.1.2.owner.associatedData = owner.owner.associatedData ∧
      result.1.1.2.rawAttempts = owner.rawAttempts := by
  exact owner_support hmac codec sender read plaintext owner nonempty ad small available before
    (result.1.1, result.2) (logged_support _ _ _ _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.send_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.send_callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.owner_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.owner_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.owner_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner.owner_logged
