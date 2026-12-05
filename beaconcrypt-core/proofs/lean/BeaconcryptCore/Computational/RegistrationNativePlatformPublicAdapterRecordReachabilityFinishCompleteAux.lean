-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen

/-! The honest registration client appends Finish on the returned public bytes. The existing ordinary frontend records the original full reply and lowers that appended call to the actual typed Finish, preserving the prefix ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore)
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- Append the public Finish call to the actual four-call prefix, using only its returned response bytes. -/
noncomputable def finishClient (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    OracleComp (Ordinary .P) (Option Pqxdh.Bytes) := do
  let response ← prefixClient edPin mlPin keyId
  match response with
  | none => pure none
  | some response =>
    if fits : response.serialized.length ≤ Usize.max then
      (Ordinary .P).query (.inr (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits)))
    else pure none

/-- The full ledger after the appended callback records exactly its native raw command and original reply. -/
def finishLedger (before : Ledger) (response : Response) (reply : RustM (Option Pqxdh.Bytes)) : Ledger :=
  RegistrationNativeLedger.record before ⟨.inl (.inr (.finish 0 response.serialized)), RegistrationNativeRawAdapter.resultOption reply⟩

/-- Callback-wise typed compilation of the appended client retains the prefix ledger and executes the original typed Finish. -/
theorem typed_client (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (keyId : U64) (ledger : Ledger) :
    (simulateQ (handler crypto wire serverKid bounds .P) (finishClient edPin mlPin keyId)).run ledger = (do
      let prior ← (simulateQ (handler crypto wire serverKid bounds .P) (prefixClient edPin mlPin keyId)).run ledger
      match prior.1 with
      | none => pure (none, prior.2)
      | some response =>
        if response.serialized.length ≤ Usize.max then
          (fun reply => (RegistrationNativeRawAdapter.resultOption reply, finishLedger prior.2 response reply)) <$>
            (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized))) :
              OracleComp RegistrationNativeRawAdapter.TypedSpec _)
        else pure (none, prior.2)) := by
  simp only [finishClient, simulateQ_bind, StateT.run_bind]
  apply bind_congr
  intro prior
  rcases prior with ⟨response, before⟩
  cases response with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some response =>
    dsimp only
    split_ifs with fits
    · rw [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
      simp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativeRawAdapter.compile, simulateQ_spec_query, RegistrationNativeRawAdapter.adapter,
        Functor.map_map]
      rw [plaintext_bytes]
      rfl
    · simp only [simulateQ_pure, StateT.run_pure]

#guard_full_output_values typed_client includes [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query, RegistrationNativeRawAdapter.adapter]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishLedger' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.typed_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.typed_client
