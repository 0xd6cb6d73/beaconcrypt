-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal
/-! The explicit source nonce stop is separate from all native Rust results. It is applied at the actual sealing suffix, after plaintext preparation. No freshness premise is needed to identify the executable client with this source-side checked journal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post key nonce)
open RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal (input)
variable {P : Type}

noncomputable def suffix (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) :
    StateT (P × SourceState) ProbComp (Option (RustM RegistrationServerRecordExecutor.Result)) := fun before =>
  if nonce pending ∈ before.2.selected.1.usedNonces then pure (none, before)
  else (fun result => (some result.1, result.2)) <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.suffix source writer pending plaintext).run before

/-- The actual key-free suffix is exactly the full source journal with its explicit nonce stop, including every native writer outcome and both used/unused nonce branches. -/
theorem client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (placeholder : ratchet.RatchetMaterial)
    (before : P × SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl true decode source.crypto (key pending))
        ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer (Post.ofPending pending) placeholder (input pending plaintext)).run before.1)).run before.2 =
      (suffix source writer pending plaintext).run before := by
  by_cases used : nonce pending ∈ before.2.selected.1.usedNonces
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_repeat source.crypto (key pending) decode writer
      (Post.ofPending pending) placeholder (input pending plaintext) before.1 before.2 used]
    simp only [suffix, StateT.run, ite_eq_left used, map_pure]
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.client source decode writer pending plaintext placeholder before used]
    simp only [suffix, StateT.run, ite_eq_right used, Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal.client
