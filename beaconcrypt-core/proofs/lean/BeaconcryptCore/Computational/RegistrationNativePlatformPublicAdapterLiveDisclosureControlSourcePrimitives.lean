-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
/-! Actual first-record KDF/hash callbacks retain all counted World state and return their original typed replies. No static writer, successful full record or cryptographic comparison is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
variable {n : Nat} {Auxiliary Reader Response : Type}
private theorem map_apply {S X Y : Type} (observe : X → Y) (work : StateT S ProbComp X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)

/-- Actual initial64 replies leave every World field except the reached callback-kind journal unchanged. -/
theorem initial (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (request : ratchet.InitialRatchetKdfRequest) (before : RegistrationWorldAgreement.State n Auxiliary) :
    (RegistrationNativePlatformServerCompletion.records coins (setup hmac) codec (.initialKdf request)).run before =
      pure (.Some (RawCtxSourceHkdf.initialResponse (setup hmac).source.crypto request),
        {before with recordRequests := before.recordRequests ++ [.initialKdf]}) := by
  rfl

/-- Actual full76 ratchet replies retain their reached primitive counter and whole World poststate. -/
theorem ratchet (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (request : ratchet.SymmetricRatchetKdfRequest) (before : RegistrationWorldAgreement.State n Auxiliary) :
    ∃ after, (RegistrationNativePlatformServerCompletion.records coins (setup hmac) codec (.ratchetKdf request)).run before =
      pure (.Some (RawCtxSourceHkdf.response (setup hmac).source.crypto request), after) := by
  exact ⟨_, rfl⟩

/-- Every actual shared-cache commitment hash callback returns a real complete64-byte digest. -/
theorem hash (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (transcript : commitment.CommitmentTranscript) (before : RegistrationWorldAgreement.State n Auxiliary)
    (previous : Unit)
    (result : (core.option.Option BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Digest × RegistrationWorldAgreement.State n Auxiliary) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformServerCompletion.records coins (setup hmac) codec (.hash transcript)).run before).run previous)) :
    ∃ digest : CtxRomAuth.CtxDigest, result.1.1 = .Some (RegistrationAuthenticationShared.digestArray digest) := by
  change result ∈ support ((simulateQ coins ((RegistrationWorldRecords.handler (setup hmac) codec (.hash transcript)).run before)).run previous) at supported
  have original : result.1 ∈ support ((RegistrationWorldRecords.handler (setup hmac) codec (.hash transcript)).run before) :=
    RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported
  dsimp only [RegistrationWorldRecords.handler, StateT.run] at original
  rw [support_map] at original
  obtain ⟨inner, called, returned⟩ := original
  simp only [RegistrationRecordPrimitives.callbacks,
    RegistrationAuthenticationShared.callbacks, MldsaSharedNative.authLift,
    simulateQ_map, simulateQ_spec_query, map_apply,
    bind_pure_comp, support_map] at called
  obtain ⟨drawn, _called, matched⟩ := called
  exact ⟨drawn.1, (congrArg Prod.fst returned).symm.trans (congrArg Prod.fst matched).symm⟩

/-- The literal mutable source hash wrapper preserves its erasure replacement and succeeds with that same typed digest. -/
theorem source_hash (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased transcript : commitment.CommitmentTranscript) (before : RegistrationWorldAgreement.State n Auxiliary)
    (previous : Unit)
    (result : (RegistrationNativePlatformCommitment.HashReply × RegistrationWorldAgreement.State n Auxiliary) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased transcript).run before).run previous)) :
    ∃ digest : CtxRomAuth.CtxDigest,
      result.1.1 = .ok (.Some (RegistrationAuthenticationShared.digestArray digest), erased) := by
  simp only [RegistrationNativePlatformSourceSeal.hash, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨called, reached, returned⟩ := supported
  cases returned
  obtain ⟨digest, actual⟩ := hash hmac codec transcript before previous called reached
  exact ⟨digest, congrArg (fun reply => RustM.ok (reply, erased)) actual⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.ratchet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.ratchet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.source_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.source_hash
