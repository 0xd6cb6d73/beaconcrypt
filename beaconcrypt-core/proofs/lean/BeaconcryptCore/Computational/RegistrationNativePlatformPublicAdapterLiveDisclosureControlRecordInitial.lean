-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead
/-! The literal complete source initial record derives both actual KDF replies internally, constructs its original sequence-one prefixed context, then executes real AEAD/hash/raw writing. The application-size cut is local; no successful callback, source-run equation or static writer is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix (Local)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "write" => RegistrationNativePlatformSourceBuild.write (RegistrationNativePlatformConcreteSource.helper reserveFrame)

/-- The full actual ratchet/AEAD/hash/writer source suffix succeeds from its derived initial prefixed context. -/
theorem from_ratchet (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerInitialSeal) (header : Std.Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.pending.context.plaintext = pending.state.application)
    (prefixed : pending.pending.pending.context.prefix = .Some header)
    (raw : pending.pending.pending.context.encoding = .Raw)
    (before : Local (n := n)) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceRecord.fromRatchetWithHash
      (RegistrationNativePlatformServerCompletion.records coins (setup hmac) codec)
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec keyView () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ completed, result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.ciphertext.val.length = 89 := by
  have request : pending.request = .ok pending.pending.pending.request := rfl
  simp only [RegistrationNativePlatformSourceRecord.fromRatchetWithHash, request,
    RegistrationNativePlatformServerRecord.continueWith, StateT.run_bind] at supported
  obtain ⟨after, actual⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.ratchet
    hmac codec pending.pending.pending.request before
  rw [actual] at supported
  obtain ⟨next, resumed, state, contextSame, _sequence, _control⟩ :=
    RegistrationRecords.server_step_kdf_refines pending
      (RawCtxSourceHkdf.response (setup hmac).source.crypto pending.pending.pending.request)
  simp only [StateT.run_pure, pure_bind, resumed, RegistrationNativePlatformServerRecord.continueResult] at supported
  obtain ⟨completed, returned, candidate, binding, _kernel, length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead.from_aead hmac codec next header
      (by simpa only [state] using one)
      (by simpa only [contextSame, state] using context)
      (by simpa only [contextSame] using prefixed)
      (by simpa only [contextSame] using raw) after previous result supported
  exact ⟨completed, returned, by simpa only [state] using candidate, by simpa only [state] using binding, length⟩

/-- Every supported complete actual first-record source execution succeeds for the one-byte control application, deriving both KDF replies and the owned source prefix internally. -/
theorem from_initial (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerInitialKdf) (one : pending.application.val.length = 1)
    (before : Local (n := n)) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceRecord.fromInitialWithHash
      (RegistrationNativePlatformServerCompletion.records coins (setup hmac) codec)
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec keyView () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ completed, result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.candidate ∧
      completed.binding = pending.binding ∧ completed.ciphertext.val.length = 89 := by
  have request : pending.request = .ok pending.pending.request := rfl
  simp only [RegistrationNativePlatformSourceRecord.fromInitialWithHash, request,
    RegistrationNativePlatformServerRecord.continueWith, StateT.run_bind] at supported
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.initial] at supported
  obtain ⟨kernel, bound, next, _kernelRun, _boundRun, _bytes, resumed, state, _entry,
      context, _sequence, _request, _input, _info⟩ := RegistrationRecords.server_kdf_prefix_refines pending
    (RawCtxSourceHkdf.initialResponse (setup hmac).source.crypto pending.pending.request)
  simp only [StateT.run_pure, pure_bind, resumed, RegistrationNativePlatformServerRecord.continueResult] at supported
  obtain ⟨completed, returned, candidate, binding, length⟩ := from_ratchet hmac codec next bound.bytes
    (by simpa only [state] using one)
    (by rw [context, state]; rfl) (by rw [context]; rfl) (by rw [context]; rfl)
    {before with recordRequests := before.recordRequests ++ [.initialKdf]} previous result supported
  exact ⟨completed, returned, by simpa only [state] using candidate, by simpa only [state] using binding, length⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial.from_ratchet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial.from_ratchet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial.from_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial.from_initial
