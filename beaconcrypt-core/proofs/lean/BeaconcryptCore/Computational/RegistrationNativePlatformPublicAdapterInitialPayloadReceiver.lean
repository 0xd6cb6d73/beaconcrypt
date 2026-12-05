-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Refinement.AdapterPublicWrapperCopy
import BeaconcryptCore.Refinement.RegistrationRecords
import BeaconcryptCore.Refinement.NativeRecordWrapper
/-! Local current-Finish boundaries distinguish the legitimate application copy from installed protocol state. Future receive completion drops its selected target-material field; staged skipped slots remain explicit and no alias or physical-erasure claim is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver
open BeaconcryptCore.Refinement

/-- The actual future-receive commit does not retain the selected target-material field, including rejection. -/
theorem future_material {Context Plaintext :Type}
    (entry :ratchet.concrete.ConcreteRatchetKernel) (context :Context)
    (pending :ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (replacement :ratchet.RatchetMaterial) (opened :core.option.Option Plaintext) :
    ratchet.concrete.ReceiveOpen.finish ⟨entry,context,.PreparedReceiveFutureCase {pending with target_material:=replacement}⟩ opened=
      ratchet.concrete.ReceiveOpen.finish ⟨entry,context,.PreparedReceiveFutureCase pending⟩ opened :=by
  cases opened <;> rfl

/-- Replacing only that consumed future target material cannot affect the literal corrected registration Finish suffix. -/
theorem finish_future_material (agreement :agreement.BeaconAgreement)
    (entry :ratchet.concrete.ConcreteRatchetKernel) (context :record.OpenFrameContext)
    (pending :ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (replacement :ratchet.RatchetMaterial) (plaintext :core.option.Option (Slice U8)) :
    registration.BeaconRecordAead.finish
      ⟨agreement,⟨⟨⟨entry,context,.PreparedReceiveFutureCase {pending with target_material:=replacement}⟩⟩⟩⟩ plaintext=
      registration.BeaconRecordAead.finish
        ⟨agreement,⟨⟨⟨entry,context,.PreparedReceiveFutureCase pending⟩⟩⟩⟩ plaintext :=by
  cases plaintext <;> rfl

/-- The actual receive publication depends on success and prepared slots, not on the successful plaintext value. -/
theorem receive_kernel {Context Plaintext :Type}
    (opening :ratchet.concrete.ReceiveOpen Context) (left right :Plaintext) :
    Prod.fst <$>ratchet.concrete.ReceiveOpen.finish opening (.Some left)=
      Prod.fst <$>ratchet.concrete.ReceiveOpen.finish opening (.Some right) :=by
  cases prepared:opening.prepared <;>
    simp only [ratchet.concrete.ReceiveOpen.finish,prepared,map_bind]
  all_goals apply bind_congr
  all_goals intro updated
  all_goals rfl

/-- The corrected registration receive suffix therefore selects the same whole kernel for either successful private plaintext. -/
theorem record_kernel (pending :registration.BeaconRecordAead) (left right :Slice U8) :
    Prod.fst <$>pending.pending.finish (.Some left)=Prod.fst <$>pending.pending.finish (.Some right) :=by
  obtain ⟨_,⟨sequence,sequenced⟩⟩:=NativeRecordWrapper.getters_normal pending.pending.pending.opening
  simp only [record_effects.RecordReceiveAead.finish,
    NativeRecordWrapper.finish_selected pending.pending.pending sequence sequenced]
  exact receive_kernel pending.pending.pending.opening _ _

abbrev CompletedPublic :=pqxdh.BeaconEstablished×session.SessionBinding×ratchet.concrete.ConcreteRatchetKernel

def publicFinish :RustM (core.result.Result registration.CompletedBeacon pqxdh.BeaconAborted)→
    RustM (core.result.Result CompletedPublic pqxdh.BeaconAborted)
  | .fail error=>.fail error
  | .div=>.div
  | .ok (.Err aborted)=>.ok (.Err aborted)
  | .ok (.Ok completed)=>.ok (.Ok (completed.control,completed.binding,completed.kernel))

/-- Equal-length private alternatives under the same authenticated ID prefix have identical literal corrected Finish results after hiding only application bytes. -/
theorem finish_public_equal (pending :registration.BeaconRecordAead) (left right :Slice U8)
    (length:left.val.length=right.val.length) (samePrefix:left.val.take 8=right.val.take 8) :
    publicFinish (pending.finish (.Some left))=publicFinish (pending.finish (.Some right)) :=by
  obtain ⟨leftKernel,_,_,leftRecord,leftFinish⟩:=RegistrationRecords.beacon_completion_refines pending (.Some left)
  obtain ⟨rightKernel,_,_,rightRecord,rightFinish⟩:=RegistrationRecords.beacon_completion_refines pending (.Some right)
  have kernel:=record_kernel pending left right
  rw [leftRecord,rightRecord] at kernel
  have sameKernel:leftKernel=rightKernel:=RustM.ok.inj kernel
  rw [leftFinish,rightFinish,sameKernel]
  dsimp only
  rw [length,samePrefix]
  split <;>rfl

variable [PublicWrapperPlatform.Material]

/-- The application still receives its exact copied bytes; hiding them from the network leaves identical installed control, binding, identifier and kernel. -/
theorem install_private_application (completed :registration.CompletedBeacon) (application :Slice U8) :
    (fun result=>(result.1.isSome,result.2)) <$>
      AdapterPublicWrapperCopy.install {completed with application:=application}=
      (fun result=>(result.1.isSome,result.2)) <$> AdapterPublicWrapperCopy.install completed :=by
  rw [AdapterPublicWrapperCopy.install_exact,AdapterPublicWrapperCopy.install_exact]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.future_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.future_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.finish_future_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.finish_future_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.install_private_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.install_private_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.receive_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.receive_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.record_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.record_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.finish_public_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.finish_public_equal
