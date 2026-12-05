-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicationSupport
import BeaconcryptCore.Computational.RegistrationNativeConcreteTuplePublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicationConcrete
import BeaconcryptCore.Computational.RegistrationNativeIdentityPublication
import BeaconcryptCore.Computational.RegistrationNativePrekeyPublication
import BeaconcryptCore.Computational.RegistrationNativeBeaconPublication
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTupleSupport
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformPublicationSupport (Possible)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable {Platform E : Type}
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
local notation "encode" => RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := Auxiliary) writer
local notation "pureEncode" => (fun view => core.option.Option.Some (RegistrationNativeSourceWriterReadback.initVector view))

/-- The literal dynamic source encoder and outgoing protocol retain the whole publicly parsed unsigned key tuple. -/
theorem publication (encoding : ∀ view bytes, Possible (encode view) (.ok (.Some bytes)) → pureEncode view = .Some bytes) (setup : Setup base KemSK)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Platform ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : registration.PublishedBeaconInit (alloc.vec.Vec U8))
    (possible : Possible (RegistrationNativePlatformBeaconPublication.begin
      (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
      encode ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
      (.ok (.Ok published))) :
    (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativePlatformConcreteSource.wire)
      (TranscriptAuthParts.absSlice published.encoded)).bind PqxdhDeploymentPublishedTuple.candidateTuple =
        some ⟨PqxdhPhase2InputBytes.word owner.prekeyPublic, setup.dh.publicKey oneTime, owner.kemPublic⟩ := by
  have original := RegistrationNativePlatformPublicationSupport.begin
    (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
      (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
    encode pureEncode encoding ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published possible
  simpa only [RegistrationNativeBeaconFrontend.inputs, PqxdhPhase2InputBytes.word_rootArray,
    RegistrationNativeBeaconPublication.pq_key] using RegistrationNativeConcreteTuplePublication.begin_tuple
      ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published original

private theorem publication_reply
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Platform ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))) (bytes : alloc.vec.Vec U8)
    (possible : Possible (match reply with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok finished) => do
          RegistrationNativePlatformGenericBundle.liftLegacy trusted
            (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
          let _ ← RegistrationNativePlatformGenericBundle.liftLegacy trusted
            (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
          pure (.ok (some finished.encoded)) : RegistrationNativePlatformGenericBundle.M source Auxiliary
            (StateT Platform ProbComp) (RustM (Option (alloc.vec.Vec U8))))
      (.ok (some bytes))) :
    ∃ finished, reply = .ok (.Ok finished) ∧ finished.encoded = bytes := by
  obtain ⟨owners, env, previous, result, supported, returned⟩ := possible
  cases reply with
  | fail error | div =>
    simp only [StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    cases returned
  | ok selected => cases selected with
    | Err error =>
      simp only [StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      cases returned
    | Ok finished =>
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
      obtain ⟨phase, _changed, advanced, _marked, literal⟩ := supported
      obtain rfl := eq_of_mem_support_pure _ literal
      exact ⟨finished, rfl, Option.some.inj (RustM.ok.inj returned)⟩

/-- Every successful literal Bundle source tree supplies the same captured owner/scalar and its complete parsed tuple. -/
theorem bundle (encoding : ∀ view bytes, Possible (encode view) (.ok (.Some bytes)) → pureEncode view = .Some bytes) (setup : Setup base KemSK)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Platform ProbComp))
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvState Auxiliary) (previous : Platform)
    (result : ((RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary) × Platform)
    (bytes : alloc.vec.Vec U8) (returned : result.1.1.1 = .ok (some bytes))
    (supported : result ∈ support ((((RegistrationNativePlatformGenericBundle.bundle trusted setup source encode index).run owners).run env).run previous)) :
    ∃ owner scalar, owners[index]? = some owner ∧
      (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativePlatformConcreteSource.wire)
        (TranscriptAuthParts.absSlice bytes)).bind PqxdhDeploymentPublishedTuple.candidateTuple =
          some ⟨PqxdhPhase2InputBytes.word owner.prekeyPublic, setup.dh.publicKey scalar, owner.kemPublic⟩ := by
  simp only [RegistrationNativePlatformGenericBundle.bundle, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    cases returned
  | some owner =>
    simp only [found] at supported
    cases phase : owner.phase with
    | initSent _ _ | established _ | aborted _ =>
      simp only [phase, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      cases returned
    | fresh =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨sampled, _sampledCall, published, called, continued⟩ := supported
      obtain ⟨finished, replyEq, encoded⟩ := publication_reply trusted index owner sampled.1.1.1 published.1.1.1 bytes
        ⟨published.1.1.2, published.1.2, published.2, result, (by
          cases valueEq : published.1.1.1 with
          | fail error => simpa only [valueEq] using continued
          | div => simpa only [valueEq] using continued
          | ok outcome => cases outcome <;> simpa only [valueEq] using continued), returned⟩
      have tuple := publication writer encoding setup trusted index owner sampled.1.1.1 finished
        ⟨sampled.1.1.2, sampled.1.2, sampled.2, published, called, replyEq⟩
      exact ⟨owner, sampled.1.1.1, rfl, encoded ▸ tuple⟩
    | freshWithCoins scalar =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨published, called, continued⟩ := supported
      obtain ⟨finished, replyEq, encoded⟩ := publication_reply trusted index owner scalar published.1.1.1 bytes
        ⟨published.1.1.2, published.1.2, published.2, result, (by
          cases valueEq : published.1.1.1 with
          | fail error => simpa only [valueEq] using continued
          | div => simpa only [valueEq] using continued
          | ok outcome => cases outcome <;> simpa only [valueEq] using continued), returned⟩
      have tuple := publication writer encoding setup trusted index owner scalar finished
        ⟨owners, env, previous, published, called, replyEq⟩
      exact ⟨owner, scalar, rfl, encoded ▸ tuple⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTupleSupport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTupleSupport.publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTupleSupport.publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTupleSupport.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTupleSupport.bundle
