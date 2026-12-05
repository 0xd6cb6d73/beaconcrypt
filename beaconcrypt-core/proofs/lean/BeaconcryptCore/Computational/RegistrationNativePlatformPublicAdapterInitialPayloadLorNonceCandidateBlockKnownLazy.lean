-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownSource
import BeaconcryptCore.Computational.RegistrationNativeG3MaterializedRetainedLazy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization
import BeaconcryptCore.Computational.RegistrationNativeG3MaterializedProtocol
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterializedTables
import BeaconcryptCore.Computational.RegistrationNativePlatformMaterializedFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformSelectiveEntropyExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicWorldObservation
/-! The sampled known-side source of the real callback-block logger reaches the existing retained lazy byte-table experiment. Actual callback tags, demand positions, source failures and the original native frontend/platform result are retained. The source translation equation is derived internally. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeG3AuditedWorld (Seeds)
open RegistrationNativeG3MaterializedLocal (handler translate)
open RegistrationNativeG3LocalKeys (State project)
open RegistrationNativeG3LocalMaterialCompletedSource (cache)
open RegistrationNativeG3LocalMaterialCompletion (put)
variable {n : Nat} {I KemSK ProviderState Reader Response A : Type} {base : OracleSpec I}
variable (table : PqxdhRecordLiftInterface.Slot n → PqxdhDeploymentHiddenLayout.Material)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)

variable {Platform E : Type}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (checks : PqxdhServerAuthExperiment.Checks) (source : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (NativeBlock)
local notation "blocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
  setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- Sampling the genuine material and seed tables on the actual known-side callback-block source has the original lazy byte-table law, with actual tags and demand positions retained. The material cap will be derived from the original adversary budget at the endpoint. -/
theorem sampled_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
    (bounded : ((simulateQ blocks work).run front).IsQueryBoundP (RegistrationNativePublicCaps.IsDemand (KemSK := KemSK)) n)
    (frame : RegistrationNativeHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq (do
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
      let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
      Prod.fst <$> RegistrationNativeG3GuardedCoupling.known setup (RegistrationNativeWire.ledgerCodec wire) route seeds
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider)
          ((simulateQ blocks work).run front)).run
            (put (RegistrationNativeG3AuditTraceRun.cold (frame,∅) ∅,world) (cache materials)).1) world)
      ((simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((simulateQ (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins provider)
          (RegistrationNativeG3MaterializedRetainedLazy.client setup wire route sign seed scalar
            ((simulateQ blocks work).run front) frame world)).run' (frame.pool,frame.provider))).run' ∅) := by
  have actual : (do
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
      let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
      (simulateQ (handler true materials seeds setup (RegistrationNativeWire.ledgerCodec wire) route wire sign seed scalar candidate provider)
        ((simulateQ blocks work).run front)).run' (RegistrationNativeG3AuditTraceRun.cold (frame,∅) ∅,world)) = (do
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
      let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
      Prod.fst <$> RegistrationNativeG3GuardedCoupling.known setup (RegistrationNativeWire.ledgerCodec wire) route seeds
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider)
          ((simulateQ blocks work).run front)).run
            (put (RegistrationNativeG3AuditTraceRun.cold (frame,∅) ∅,world) (cache materials)).1) world) := by
    exact bind_congr fun materials => bind_congr fun seeds =>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownSource.program_source
        materials setup (RegistrationNativeWire.ledgerCodec wire) route wire sign seed scalar candidate provider
        checks source selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        seeds work front (RegistrationNativeG3AuditTraceRun.cold (frame,∅) ∅,world)
  rw [← actual]
  exact RegistrationNativeG3MaterializedRetainedLazy.program_source setup wire route sign seed scalar candidate provider
    ((simulateQ blocks work).run front) bounded frame world
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy.sampled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy.sampled_source
