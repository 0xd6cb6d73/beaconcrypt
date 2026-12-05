-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions
/-! Every actual current nonexhausted source send identifies its own recorded registration root, original directional counter, full reached KDF response and exact selected seal material. Exhaustion is explicit and invokes no material capability. Dynamic writer refusals retain the same receipt, and interpreted byte aliases require no injectivity assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt
open BeaconcryptCore.Refinement
open RawCtxSourceChainHandles
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin scan sendInput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads (isBeacon)
variable {Context : Type}

private theorem request_ext (first second : SymmetricRatchetKdfRequest)
    (input : first.input = second.input) (info : first.info = second.info) : first = second := by
  cases first
  cases second
  cases input
  cases info
  rfl

/-- Native send resumption uses exactly the full key and nonce decoded from its same reached response. -/
theorem resume_material (pending : SendKdf Context) (response : RatchetKdfResponse) :
    (RawCtxSourceSend.resumeSend pending response).material = (RawCtxInterpretedReceive.decodeResponse response).2 := by
  obtain ⟨stepped, step, ready⟩ := RawCtxSourceSend.resumeSend_fields pending response
  rw [ready]
  have exactResponse := RawCtxInterpretedReceive.decodeResponse_exact response
  simp only [RawCtxInterpretedReceive.nativeStep, step, RawCtxMaterialInterpretation.rust_map_ok] at exactResponse
  exact congrArg Prod.snd (RustM.ok.inj exactResponse)

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {I KemSK Reader Response P E R : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The same actual send either exhausts without a KDF, or reaches the material at its actual recorded root/direction/counter and a positive next wire sequence. No KDF reply or root equation is supplied by the caller. -/
theorem current_send (view : AdapterPublicWrapperState.MaterialView mlSource KemSK) (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (recorded : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (owner : RecordOwner) (entry : ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some entry)
    (context : RawCtxSourceSend.SealContext) (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (result : (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted) × (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT
      (RawCtxSourceSend.send entry context)).run before)) :
    (entry.refined.control.send_sequence = core.num.U64.MAX ∧ result.1.1 = entry ∧ result.1.2 = none) ∨
    ∃ origin pending response afterKdf,
      shadow.roots owner = some origin ∧ RawCtxSourceSend.beginSend entry context = .SendKdfRequested pending ∧
      (response, afterKdf) ∈ support
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT)
          (.inl pending.request)).run before) ∧
      (result.1.2, result.2) ∈ support
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT)
          (.inr (RawCtxSourceSend.resumeSend pending response))).run afterKdf) ∧
      (RawCtxSourceSend.resumeSend pending response).material = materialOf setup.source id
        (sendInput (isBeacon origin.birth) origin entry.refined.control.send_sequence.val) ∧
      (RawCtxSourceSend.resumeSend pending response).sequence.val = entry.refined.control.send_sequence.val + 1 ∧
      0 < (RawCtxSourceSend.resumeSend pending response).sequence.val ∧
      (RawCtxSourceSend.resumeSend pending response).context = context ∧
      result.1.1 = (RawCtxSourceSend.resumeSend pending response).advanced := by
  by_cases exhausted : entry.refined.control.send_sequence = core.num.U64.MAX
  · rw [RawCtxSourceSend.send_exhausted entry context exhausted] at supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Or.inl ⟨exhausted, rfl, rfl⟩
  have returned : RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.sendChain owner) objects =
      some (.chain entry.refined.send_chain) := by
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.map_some]
  obtain ⟨origin, current, root, atKernel, chain⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.send setup.source view views shadow objects recorded owner
      entry.refined.send_chain returned
  have same : current = entry := Option.some.inj (atKernel.symm.trans selected)
  subst current
  obtain ⟨pending, began, _entry, sameContext, input, info, _sequence, next, _receive, _cache⟩ :=
    RawCtxSourceSend.beginSend_fields entry context exhausted
  rw [RawCtxSourceSend.send, began] at supported
  obtain ⟨response, afterKdf, reply, afterSeal, called, sealed, same⟩ :=
    RawCtxSourceSend.requested_support _ pending before result supported
  have exactResponse := RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions.current_kdf
    setup codec reserve pending.request before afterKdf response called
  have request : pending.request = RawCtxChainSend.nativeRequest
      (chainOf setup.source id (sendInput (isBeacon origin.birth) origin entry.refined.control.send_sequence.val)) :=
    request_ext _ _ (input.trans (congrArg RatchetChain.bytes chain)) info
  have exactMaterial : (RawCtxSourceSend.resumeSend pending response).material = materialOf setup.source id
      (sendInput (isBeacon origin.birth) origin entry.refined.control.send_sequence.val) := by
    rw [resume_material, exactResponse, request]
    rfl
  obtain ⟨stepped, _step, ready⟩ := RawCtxSourceSend.resumeSend_fields pending response
  have sequence : (RawCtxSourceSend.resumeSend pending response).sequence.val = entry.refined.control.send_sequence.val + 1 := by
    rw [ready]
    exact next
  have contextEq : (RawCtxSourceSend.resumeSend pending response).context = context := by
    rw [ready]
    exact sameContext
  cases same
  exact Or.inr ⟨origin, pending, response, afterKdf, root, began, called, sealed, exactMaterial,
    sequence, by omega, contextEq, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt.resume_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt.resume_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt.current_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageSendReceipt.current_send
