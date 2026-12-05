-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt
/-! Complete current source owner sends cut to their same actual rooted selected-material callback, including empty input, exhaustion, dynamic writer refusal and whole-kernel publication. Source application, target, sender and AD arguments are derived by the original owner prelude. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendOwnerReceipt
open BeaconcryptCore.Refinement
open RawCtxSourceChainHandles
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (sendInput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads (isBeacon)
variable {S P Metadata J K : Type} {spec : OracleSpec J} {target : OracleSpec K}

private theorem flatten_compose (impl : QueryImpl spec (StateT S (StateT P ProbComp)))
    (compiler : QueryImpl target (OracleComp spec)) :
    (impl ∘ₛ compiler).flattenStateT = impl.flattenStateT ∘ₛ compiler := by
  funext query before
  change (fun result => (result.1.1, result.1.2, result.2)) <$>
      ((simulateQ impl (compiler query)).run before.1).run before.2 =
    (simulateQ impl.flattenStateT (compiler query)).run before
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp]

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {I KemSK Reader Response E R : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}

/-- The literal native send either rejects empty/exhausted without callbacks, or reaches its own actual rooted material and exact source context before the real writer result. -/
theorem current_send (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (view : AdapterPublicWrapperState.MaterialView mlSource KemSK) (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (recorded : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (address : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (owner : RawCtxWholeOwner.OwnerState Metadata)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views address objects = some owner.owner.kernel)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) ×
      (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (actual : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
      ((RawCtxMixedOwner.ownerImpl sender decode (.inl plaintext)).run owner)).run before)) :
    result = ((none, owner), before) ∨
    ∃ origin pending response afterKdf,
      plaintext.isEmpty = false ∧ shadow.roots address = some origin ∧
      RawCtxSourceSend.beginSend owner.owner.kernel
        ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩ = .SendKdfRequested pending ∧
      (response, afterKdf) ∈ support
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT
          (.inl pending.request)).run before) ∧
      (result.1.1, result.2) ∈ support
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT
          (.inr (RawCtxSourceSend.resumeSend pending response))).run afterKdf) ∧
      (RawCtxSourceSend.resumeSend pending response).material = materialOf setup.source id
        (sendInput (isBeacon origin.birth) origin owner.owner.kernel.refined.control.send_sequence.val) ∧
      (RawCtxSourceSend.resumeSend pending response).sequence.val = owner.owner.kernel.refined.control.send_sequence.val + 1 ∧
      0 < (RawCtxSourceSend.resumeSend pending response).sequence.val ∧
      (RawCtxSourceSend.resumeSend pending response).context =
        ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩ ∧
      result.1.2 = {owner with owner := {owner.owner with kernel := (RawCtxSourceSend.resumeSend pending response).advanced}} := by
  let native := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve
  let context : RawCtxSourceSend.SealContext := ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩
  have callback : ((native.flattenStateT ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter) =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT := by
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative, flatten_compose, flatten_compose]
  change result ∈ support ((simulateQ native.flattenStateT
    (simulateQ RawCtxMixedOwner.sendAdapter ((RawCtxSourceSend.sendOwner sender plaintext).run owner))).run before) at actual
  rw [← QueryImpl.simulateQ_compose] at actual
  unfold RawCtxSourceSend.sendOwner at actual
  dsimp only [StateT.run] at actual
  by_cases empty : plaintext.isEmpty = true
  · simp only [empty, ite_true, simulateQ_pure] at actual
    change result ∈ support (pure ((none, owner), before) : ProbComp _) at actual
    rw [mem_support_pure_iff] at actual
    exact Or.inl actual
  · simp only [empty] at actual
    change result ∈ support ((simulateQ (native.flattenStateT ∘ₛ RawCtxMixedOwner.sendAdapter) (do
      let sent ← simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send owner.owner.kernel context)
      pure (sent.2, {owner with owner := {owner.owner with kernel := sent.1}}))).run before) at actual
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at actual
    obtain ⟨sent, called, same⟩ := actual
    rw [← QueryImpl.simulateQ_compose, callback] at called
    have sourceCut := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt.current_send
      setup codec reserve view views shadow objects recorded address owner.owner.kernel selected context before sent called
    rcases sourceCut with ⟨exhausted, _kernel, _reply⟩ | ⟨origin, pending, response, afterKdf, root, began, kdf, sealed, materialAt, sequence, positive, contextEq, finished⟩
    · rw [RawCtxSourceSend.send_exhausted _ context exhausted] at called
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
      cases called
      exact Or.inl same
    · cases same
      exact Or.inr ⟨origin, pending, response, afterKdf, by simpa using empty, root, began, kdf, sealed,
        materialAt, sequence, positive, contextEq, by rw [finished]⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendOwnerReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendOwnerReceipt.current_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendOwnerReceipt.current_send
