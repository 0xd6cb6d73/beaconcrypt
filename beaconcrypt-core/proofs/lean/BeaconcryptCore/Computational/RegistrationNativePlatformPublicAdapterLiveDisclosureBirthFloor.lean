-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
/-! Counter lower bounds follow the actual source send/receive and post-registration birth. These are operational facts, including optional refusal, rather than a secrecy premise or a no-install schedule assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor
open RawCtxSourceChainHandles
variable {S Metadata : Type}

/-- The actual post-registration Server birth has consumed sequence one. -/
theorem server_counter (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : RatchetChain) (current : ConcreteRatchetKernel)
    (actual : nativeKernel source id <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server root = .ok current) :
    current.refined.control.send_sequence = 1#u64 := by
  have projected := congrArg (Functor.map (fun kernel : ConcreteRatchetKernel => kernel.refined.control.send_sequence)) actual
  change RustM.ok (1#u64) = RustM.ok current.refined.control.send_sequence at projected
  exact (RustM.ok.inj projected).symm

/-- Actual source admission either keeps an exhausted counter or advances it exactly once. -/
theorem send_counter {Context Output : Type}
    (impl : QueryImpl (RawCtxSourceSend.SendSpec Context Output) (StateT S ProbComp))
    (entry : ConcreteRatchetKernel) (context : Context) (before : S)
    (result : (ConcreteRatchetKernel × Option Output) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxSourceSend.send entry context)).run before)) :
    entry.refined.control.send_sequence.val ≤ result.1.1.refined.control.send_sequence.val := by
  by_cases exhausted : entry.refined.control.send_sequence = core.num.U64.MAX
  · rw [RawCtxSourceSend.send_exhausted entry context exhausted] at supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact le_refl _
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, advanced, _⟩ :=
      RawCtxSourceSend.send_nonexhausted_support impl entry context before exhausted result supported
    omega

/-- Every optional result of the actual source owner send keeps or advances its counter. -/
theorem send_owner (impl : QueryImpl RawCtxSourceSend.PrimitiveSpec (StateT S ProbComp))
    (sender : U64) (plaintext : Pqxdh.Bytes) (owner : RawCtxWholeOwner.OwnerState Metadata)
    (before : S) (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support (RawCtxSourceSend.sendGame impl sender plaintext owner before)) :
    owner.owner.kernel.refined.control.send_sequence.val ≤ result.1.2.owner.kernel.refined.control.send_sequence.val := by
  unfold RawCtxSourceSend.sendGame RawCtxSourceSend.sendOwner at supported
  split at supported
  all_goals change result ∈ support ((simulateQ impl _).run before) at supported
  · change result ∈ support (pure ((none, owner), before) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    subst result
    exact le_refl _
  · change result ∈ support ((simulateQ impl (do
      let sent ← simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send owner.owner.kernel
        ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩)
      pure (sent.2, { owner with owner := { owner.owner with kernel := sent.1 } }))).run before) at supported
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨sent, called, rfl⟩ := supported
    rw [← QueryImpl.simulateQ_compose] at called
    exact send_counter (impl ∘ₛ RawCtxSourceSend.adapter) owner.owner.kernel _ before sent called

/-- Raw rejection and every actual optional opening preserve the complete source sending counter. -/
theorem receive_owner (impl : QueryImpl RawCtxWholeOwner.PrimitiveSpec (StateT S ProbComp))
    (decode : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes) (owner : RawCtxWholeOwner.OwnerState Metadata)
    (before : S) (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support (RawCtxWholeOwner.rawGame impl decode bytes owner before)) :
    result.1.2.owner.kernel.refined.control.send_sequence = owner.owner.kernel.refined.control.send_sequence := by
  rcases RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt.raw
    impl decode bytes owner before result supported with rejected | ⟨frame, slices, received, _, _, _, _, called, same⟩
  · rw [rejected]
    rfl
  · rw [same]
    exact (RawCtxReceiveSendFields.receive_fields (impl ∘ₛ RawCtxWholeOwner.adapter) before
      owner.owner.kernel frame.sequence ⟨bytes, frame, owner.owner.associatedData⟩ received called).2


/-- One complete current mixed-owner callback is monotone under an arbitrary stateful native interpreter. -/
theorem owner (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (prior : RawCtxWholeOwner.OwnerState Metadata) (before : S)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((RawCtxMixedOwner.ownerImpl sender decode query).run prior)).run before)) :
    prior.owner.kernel.refined.control.send_sequence.val ≤ result.1.2.owner.kernel.refined.control.send_sequence.val := by
  cases query with
  | inl plaintext =>
    change result ∈ support ((simulateQ impl (simulateQ RawCtxMixedOwner.sendAdapter
      ((RawCtxSourceSend.sendOwner sender plaintext).run prior))).run before) at supported
    rw [← QueryImpl.simulateQ_compose] at supported
    exact send_owner (impl ∘ₛ RawCtxMixedOwner.sendAdapter) sender plaintext prior before result supported
  | inr bytes =>
    change result ∈ support ((simulateQ impl (simulateQ RawCtxMixedOwner.receiveAdapter
      ((RawCtxWholeOwner.rawReceive decode bytes).run prior))).run before) at supported
    rw [← QueryImpl.simulateQ_compose] at supported
    exact le_of_eq (congrArg (fun value : U64 => value.val)
      (receive_owner (impl ∘ₛ RawCtxMixedOwner.receiveAdapter) decode bytes prior before result supported)).symm


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.server_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.server_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.send_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.send_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.send_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.send_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.receive_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.receive_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.owner
