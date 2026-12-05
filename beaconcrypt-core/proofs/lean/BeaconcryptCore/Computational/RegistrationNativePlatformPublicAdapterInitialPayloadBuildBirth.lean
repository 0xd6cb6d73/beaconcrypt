-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPackedState
/-! The literal current physical firstRecord callback supplies its own stateful source trace and exact consumed-root kernel birth. Native/backend/platform effects are retained jointly; no source sign event or static writer premise is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBuildBirth
open BeaconcryptCore.Refinement
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPackedState (pack pure_pack bind_pack)
variable {n :Nat} {I KemSK P E Reader Response :Type} {base :OracleSpec I}
variable [primitive :AdapterSealPrimitive.Operations]

/-- A supported literal current first-record callback internally derives its actual KDF/hash/seal/writer trace and post-sequence-one Server handle kernel. -/
theorem firstRecord (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :PqxdhServerAuthExperiment.Setup base KemSK) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    (view :RegistrationNativePlatformSourceSeal.KeyView) (failure :primitive.Error)
    (allocation :RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper :QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (erased :commitment.CommitmentTranscript) (initial :registration.ServerInitialKdf)
    (hashed :registration.ServerResponseHash) (before after :Backend n KemSK) (previous next :P)
    (supported :((.ok (.Ok hashed),after),next)∈support
      (((RegistrationNativePlatformPublicAdapterBuildRecord.firstRecord coins setup codec view failure allocation helper erased initial).run before).run previous))
    (control :pqxdh.ServerState) (pin :session.ServerAuthenticationPin) (availability :pqxdh.KeyIdAvailability)
    (agreed :agreement.ServerAgreement) (application :Slice U8)
    (began :RegistrationAd.ServerAdmission control pin availability agreed application initial):
    RawCtxSourceChainHandles.nativeKernel setup.source id <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server agreed.root=.ok hashed.kernel:=by
  have packed:(.ok (.Ok hashed),(after,next))∈support
      ((pack (RegistrationNativePlatformPublicAdapterBuildRecord.firstRecord coins setup codec view failure allocation helper erased initial)).run
        (before,previous)):=by
    change (.ok (.Ok hashed),(after,next))∈support
      ((fun result=>(result.1.1,result.1.2,result.2)) <$>
        (((RegistrationNativePlatformPublicAdapterBuildRecord.firstRecord coins setup codec view failure allocation helper erased initial).run before).run previous))
    rw [support_map]
    exact ⟨((.ok (.Ok hashed),after),next),supported,rfl⟩
  have hom:Cslib.IsMonadHom (StateT (Backend n KemSK) (StateT P ProbComp))
      (StateT (Backend n KemSK×P) ProbComp)
      (fun {A} (work:StateT (Backend n KemSK) (StateT P ProbComp) A)=>pack work):=
    Cslib.IsMonadHom.mk' pure_pack bind_pack
  unfold RegistrationNativePlatformPublicAdapterBuildRecord.firstRecord at packed
  rw [RegistrationNativePlatformSourceRecord.fromInitialWithHash_map hom] at packed
  change (.ok (.Ok hashed),(after,next))∈support
    ((RegistrationNativePlatformSourceRecord.fromInitialWithHash
      (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
      (fun request=>pack (RegistrationNativePlatformPublicAdapterSealBackend.sealing coins setup codec view failure allocation request))
      (fun transcript=>pack (RegistrationNativePlatformPublicAdapterSealBackend.hash coins setup codec erased transcript))
      (fun request=>pack (StateT.lift (RegistrationNativePlatformSourceCompletion.writeWith helper request))) initial).run (before,previous)) at packed
  obtain ⟨trace⟩:=RegistrationNativePlatformRecordTrace.run _ _ _ _ initial hashed (before,previous) (after,next) packed
  exact RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth.physical_trace coins setup codec trace
    control pin availability agreed application began

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBuildBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBuildBirth.firstRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBuildBirth.firstRecord
