-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildPrimitives
/-! First-record publication uses the original stateful record writer, Server signing attempts, response encoder and typed kernel installation. Chronological receipts and every source refusal or Rust failure are retained before the root-free frontend commits its public control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section BuildPublish
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The actual extracted record writer retains its reached platform state and appends the source marker after its reply. -/
noncomputable def writeRecordH
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (Slice U8))) := do
  let reply ← RegistrationNativePlatformSourceCompletion.writeWith
    (fun query => platformWorkH (helper query)) request
  recordKindH .write false
  pure reply

/-- Actual outgoing signing shares the World hash cache and records every configured Server credential attempt after sampling. -/
noncomputable def signingH (credential : RegistrationNativeMldsa.Credential source) :
    QueryImpl RegistrationSigningShared.Spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .hash request => worldWorkH (effectsH (.inr (.hash (RegistrationInputs.hashBytes request))))
  | .sign request payload digest => do
      let reply ← worldWorkH (sampledH (RegistrationNativeMldsa.owned source credential request))
      nativeWorkH fun before => pure ((), { before with server := { before.server with world :=
        { before.server.world with signing := before.server.world.signing ++
          [⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes reply⟩, digest⟩] } } })
      pure reply

/-- The original extracted response encoder runs through the configured writer without an extra record marker. -/
noncomputable def encodeResponseH
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  RegistrationNativePlatformSourceCompletion.encodeWith (fun query => platformWorkH (writer query)) view

/-- Typed installation executes its original vacancy guard and single administrative charge. -/
noncomputable def installKernelH (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Bool :=
  worldWorkH fun before => pure (installServerKernelH keyId binding kernel before)

variable [primitives : AdapterSealPrimitive.Operations]

/-- The actual root-reference schedule and dynamic suffix retain all source state and failure branches, with an opaque kernel supplied only to typed installation. -/
noncomputable def buildServiceH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) (alloc.vec.Vec U8) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program
    (serverScheduleH setup.source) (sealingH setup codec view failure allocation)
    (recordHashH setup codec erased) (writeRecordH helper) (signingH credential)
    (encodeResponseH writer) installKernelH

end BuildPublish
#guard_full_output_values writeRecordH includes [RegistrationNativePlatformSourceCompletion.writeWith]
#guard_full_output_values signingH includes [RegistrationNativeMldsa.owned, sampledH]
#guard_full_output_values encodeResponseH includes [RegistrationNativePlatformSourceCompletion.encodeWith]
#guard_full_output_values buildServiceH includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program, installServerKernelH]
#guard_full_output_values buildServiceH excludes [renderNative, renderKernel]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH
