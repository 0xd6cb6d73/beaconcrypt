-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBeaconAgreement
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic
/-! First-opening payload transport retains the source control, frame context, sequence and slot metadata. Old and next chain coordinates are assigned separately, so equal dummy bytes cannot merge distinct opaque positions. The commitment transcript is rebuilt with the actual cell-derived key and nonce. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

abbrev OpenResultH := RustM (core.result.Result
  (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) pqxdh.BeaconAborted)

/-- The original old entry and future window retain all public fields while carrying distinct old and next opaque chain addresses. -/
def firstOpeningPendingH (committed : registration.BeaconRecordCommitment)
    (first second : ChainH) (advanced : KernelH) (material : RatchetMaterial) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.Pending ChainH ChainH :=
  let raw := committed.pending.pending.opening
  let prepared : PreparedReceive ChainH RatchetMaterial := match raw.prepared with
    | .PreparedReceiveCachedCase cached => .PreparedReceiveCachedCase cached
    | .PreparedReceiveFutureCase future => .PreparedReceiveFutureCase
        { RawCtxChainInterpretation.mapPendingChain (fun _ => advanced.receive_chain) future with
          target_material := material }
  ⟨RawCtxChainInterpretation.mapChains (fun _ => second) (fun _ => first) raw.entry.refined,
    raw.context, prepared⟩

/-- Actual material and the retained source AD/tag/sender/sequence supply the original extracted commitment builder. -/
def openingTranscriptH
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.Pending ChainH ChainH)
    (material : RatchetMaterial) : RustM commitment.CommitmentTranscript := do
  let sequence ← RawCtxInterpretedOpening.sequence pending
  commitment.build_commitment_transcript material.key.bytes material.nonce.bytes
    pending.context.associated_data pending.context.tag sequence pending.context.sender_kid

/-- Literal source rejection retains the original candidate's public aborted control. -/
def openingRejectedH (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) : OpenResultH :=
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)

#guard_full_output_values firstOpeningPendingH includes [RawCtxChainInterpretation.mapPendingChain]
#guard_full_output_values openingTranscriptH includes [commitment.build_commitment_transcript]
#guard_full_output_values firstOpeningPendingH excludes [renderKernel, renderNative]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.OpenResultH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.OpenResultH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.firstOpeningPendingH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.firstOpeningPendingH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingTranscriptH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingTranscriptH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingRejectedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingRejectedH
