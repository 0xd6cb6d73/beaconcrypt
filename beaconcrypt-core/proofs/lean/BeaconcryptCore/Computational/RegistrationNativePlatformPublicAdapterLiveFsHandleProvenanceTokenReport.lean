-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceAcceptProgress
/-! A successful actual retained token receives exactly the source tag of its final root receipt. The ghost update is the original final-entry rule, distinct from Finish's last-present selection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem tokenReceipt_report (before after : List (Option Handle) × StateH n source P KemSK)
    (token : Nat) (actual : TokenReceipt before after token) :
    ∃ ready handle, token = before.2.1.1.server.sessions.length ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      after.2.1.1.roots ready.reference = handle ∧
      reportH before.2.1.2.2 after.2.1.2.2 = [(some handle, keyTag ready.reference)] := by
  rcases actual with ⟨word, ready, ⟨entry, handle, reads, _observed, _entryWord, reply, admitted, reference, rooted⟩, slot, sessions⟩
  refine ⟨ready, handle, slot, sessions, rooted, ?_⟩
  simp only [reportH, reads, List.drop_left, List.map_cons, List.map_nil, reply]
  rw [coordinate_key entry admitted, ← reference]

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]

theorem low_accept_tag (cfg : Runtime n source P KemSK E base) (rootIndex parsed : Nat)
    (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK) (token : Nat)
    (supported : result ∈ support ((lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before))
    (successful : result.1.1 = some token) :
    ∃ ready handle, token = before.1.1.server.sessions.length ∧
      result.2.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      result.2.1.1.roots ready.reference = handle ∧
      ((reportH before.1.2.2 result.2.1.2.2).getLast?.bind Prod.snd) = keyTag ready.reference := by
  obtain ⟨ready, handle, slot, sessions, rooted, reported⟩ := tokenReceipt_report ([], before)
    (result.1.2, result.2) token (low_accept_success cfg rootIndex parsed raw before result token supported successful)
  exact ⟨ready, handle, slot, sessions, rooted, by rw [reported]; rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenReceipt_report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenReceipt_report

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_tag
