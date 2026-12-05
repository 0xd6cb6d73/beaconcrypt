-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconRaw
/-! Expose the actual first Beacon opening query and all source refusal branches before replacing its selected key with a private CTX oracle. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen
open PqxdhJointKdfGame PqxdhOrderedChainHybrids

/-- The first opening uses the actual sequence, AD, sender and protected payload from the source descriptor. -/
def opened (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) : RawCtxWholeOwner.OpenInput :=
  ⟨RawCtxFreshChainCut.concreteMaterial (material output.1), 1#u64, RegistrationBeaconBoundSource.context descriptor⟩

private def pending (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    ratchet.concrete.ReceiveOpen RawCtxWholeOwner.OpenContext :=
  RawCtxInterpretedOpening.toNative (RawCtxChainInterpretation.mapOpeningChains
    (fun _ : RawCtxSelectedChain.Slot => RawCtxSelectedChain.unusedChain)
    (fun _ : RawCtxSelectedChain.Slot => RawCtxSelectedChain.unusedChain)
    ⟨PqxdhServerAuthBeaconFactor.initial output.2, RegistrationBeaconBoundSource.context descriptor,
      .PreparedReceiveFutureCase
        ⟨⟨0#u64, 1#u64, ⟨Std.Array.repeat 50#usize 0#u64, 0#u8⟩⟩,
          .known (RawCtxFreshChainCut.concreteChain (nextChain output.1)), Std.Array.repeat 50#usize .None,
          1#u64, RawCtxFreshChainCut.concreteMaterial (material output.1), 0#u8, 0#u8, 0#u8⟩⟩)

private theorem pending_input (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    RawCtxWholeOwner.arguments (pending descriptor output) = some (opened descriptor output) := by
  unfold RawCtxWholeOwner.arguments
  have hm : (pending descriptor output).material_total.choose = .Some (RawCtxFreshChainCut.concreteMaterial (material output.1)) := by
    apply RustM.ok.inj
    exact (pending descriptor output).material_total.choose_spec.symm.trans (by rfl)
  have hs : (pending descriptor output).sequence_total.choose = 1#u64 := by
    apply RustM.ok.inj
    exact (pending descriptor output).sequence_total.choose_spec.symm.trans (by rfl)
  simp only [hm, hs, opened, pending]
  rfl

/-- At the admitted source frame the exact first-record program has one optional opening query; invalid frames return the original abort. -/
theorem program_one (source : FixedHkdfSha512NoSaltSource) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) :
    RegistrationBeaconSeed.program source descriptor output =
      if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
        (fun reply => RegistrationBeaconBoundSource.observe descriptor
          (PqxdhRecordLiftWorld.kernel .beacon (nextChain output.1, output.2))
          (RawCtxOwnerResult.mapReply (RawCtxWholeOwner.decrypted (opened descriptor output)) reply)) <$>
            (RawCtxWholeOwner.PrimitiveSpec.query (.inr (opened descriptor output)) : OracleComp RawCtxWholeOwner.PrimitiveSpec (core.option.Option Pqxdh.Bytes))
      else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)) := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [RegistrationBeaconSeed.program, valid, ite_true]
    simp only [PqxdhServerAuthBeaconFactor.primLabels, QueryImpl.apply_compose]
    rw [simulateQ_ofLift_eq_self]
    change (fun reply => RegistrationBeaconBoundSource.observe descriptor
        (PqxdhRecordLiftWorld.kernel .beacon (nextChain output.1, output.2)) reply) <$>
      RawCtxWholeOwner.adapter (.inr (pending descriptor output)) = _
    rw [RawCtxWholeOwner.adapter_present _ _ (pending_input descriptor output)]
    simp only [bind_pure_comp, Functor.map_map]
    rfl
  · simp only [RegistrationBeaconSeed.program, valid, ite_false]

#guard_full_output_values program_one includes [RawCtxWholeOwner.adapter_present, pending_input]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.opened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.opened
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.program_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.program_one
