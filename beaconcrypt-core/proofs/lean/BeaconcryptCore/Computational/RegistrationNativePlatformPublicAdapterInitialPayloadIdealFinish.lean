-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen
/-! The actual corrected sequence-one Finish public result uses only the ideal reply's length and assigned-ID prefix. The actual application bytes remain available in the original legitimate result; the public ideal continuation has no application-byte opening outlet. All malformed/oversized/rejected source branches remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish
open CtxRomAuth AdaptiveCtxReceive
open RegistrationBeaconBoundSource (PublicAgreement frame context)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (payloadView project)
open RegistrationNativePlatformPublicAdapterInitialPayloadReceiver (publicFinish CompletedPublic)

noncomputable def complete (descriptor : PublicAgreement) (seed : PqxdhRecordLiftSeed.Seed)
    (reply : Option (Nat × Pqxdh.Bytes)) : RustM (core.result.Result CompletedPublic pqxdh.BeaconAborted) :=
  match reply with
  | none => .ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)
  | some payload =>
    if payload.1 ≤ Usize.max then
      if 8 < payload.1 ∧ payload.2 = Pqxdh.LE64 descriptor.candidate.assigned_key_id.val then
        .ok (.Ok (⟨descriptor.candidate.server_binding, descriptor.candidate.assigned_key_id⟩,
          BeaconcryptCore.Refinement.RegistrationPublication.completedBinding descriptor.binding descriptor.candidate.assigned_key_id,
          PqxdhRecordLiftWorld.kernel .beacon seed))
      else .ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)
    else .ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)

/-- The literal current source observation, including native byte conversion and admission, factors through only the public ideal reply. -/
theorem finish_source (descriptor : PublicAgreement) (seed : PqxdhRecordLiftSeed.Seed) (reply : Option Pqxdh.Bytes) :
    publicFinish (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor seed reply) =
      complete descriptor seed (payloadView <$> reply) := by
  cases reply with
  | none => rfl
  | some bytes =>
    by_cases fits : bytes.length ≤ Usize.max
    · simp [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish,
        RegistrationBeaconBoundSource.observe, RegistrationBeaconBoundSource.atRoot, RawCtxSharedOpeningConsumer.apiReply,
        RegistrationRawReceiveBridge.finishAdmission, RegistrationAuthenticationShared.openedBytes, fits,
        context, frame, payloadView, List.map_take, List.map_map, Function.comp_def,
        publicFinish, RegistrationRawReceiveBridge.completed, complete]
      split_ifs <;> rfl
    · simp [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish,
        RegistrationBeaconBoundSource.observe, RegistrationBeaconBoundSource.atRoot, RawCtxSharedOpeningConsumer.apiReply,
        RegistrationRawReceiveBridge.finishAdmission, RegistrationAuthenticationShared.openedBytes, dite_eq_right fits,
        publicFinish, complete, payloadView]
      exact fun impossible => False.elim (fits impossible)

noncomputable def ordinary (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    OracleComp ReceiveSpec (RustM RegistrationBeaconRecordExecutor.Result) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor) then
    match parsed : RawCtxFrameDecoding.fromPayload (frame descriptor).payload with
    | none => pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))
    | some slices =>
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor seed <$>
        ReceiveSpec.query (.inr (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target))
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

noncomputable def client (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec
      (RustM (core.result.Result CompletedPublic pqxdh.BeaconAborted)) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor) then
    match parsed : RawCtxFrameDecoding.fromPayload (frame descriptor).payload with
    | none => pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))
    | some slices =>
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      complete descriptor seed <$> RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec.query
        (.openRecord (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target))
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

/-- The actual ordinary initial Finish client is precisely the existing selected dynamic client under its original selected-query forwarding. -/
theorem selected (descriptor : PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    simulateQ RawCtxSelectedSealConsumer.liftSelected (ordinary descriptor nonce seed) =
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed := by
  unfold ordinary RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor)
  · have admitted : ¬ (frame descriptor).payload.length ≤ 80 := by have := valid.2.1; omega
    simp only [dite_eq_left valid]
    split
    · rename_i rejected
      simp only [RawCtxFrameDecoding.fromPayload, ite_eq_right admitted] at rejected
      cases rejected
    · rename_i slices parsed
      split
      · rename_i rejected
        simp only [RawCtxFrameDecoding.fromPayload, ite_eq_right admitted] at rejected
        cases rejected
      · rename_i other otherParsed
        have same : other = slices := Option.some.inj (otherParsed.symm.trans parsed)
        subst other
        simp only [simulateQ_map, simulateQ_spec_query, RawCtxSelectedSealConsumer.liftSelected,
          RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall]
  · simp only [dite_eq_right valid, simulateQ_pure]

/-- Every actual initial Finish branch, including modified and replayed responses, uses the restricted public ideal opening interface and retains its exact ideal cache/history poststate. -/
theorem client_source (decode : RawDecoder) (descriptor : PublicAgreement) (nonce : CtxNonce)
    (seed : PqxdhRecordLiftSeed.Seed) (before : ReceiveState) :
    Prod.map publicFinish project <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) (ordinary descriptor nonce seed)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode)
        (client descriptor nonce seed)).run (project before) := by
  unfold ordinary client
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor)
  · have admitted : ¬ (frame descriptor).payload.length ≤ 80 := by have := valid.2.1; omega
    simp only [dite_eq_left valid]
    split
    · rename_i rejected
      simp only [RawCtxFrameDecoding.fromPayload, ite_eq_right admitted] at rejected
      cases rejected
    · rename_i slices parsed
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      have actual := RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.raw_source decode
        (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target) before
      have observed := congrArg (Functor.map (Prod.map (complete descriptor seed) id)) actual
      simp only [simulateQ_map, StateT.run_map, simulateQ_spec_query,
        Functor.map_map, Prod.map, id_eq, finish_source,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler, target] at observed ⊢
      convert observed using 1 <;> rfl
  · simp only [dite_eq_right valid, simulateQ_pure, StateT.run_pure, map_pure, Prod.map, publicFinish]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client_source
