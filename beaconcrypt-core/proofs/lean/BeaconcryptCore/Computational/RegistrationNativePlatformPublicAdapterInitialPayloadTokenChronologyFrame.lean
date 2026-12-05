-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce
/-! Exact current callback token-content frames support source authentication-time receipts. Ordinary calls retain the actual token table, Build only removes its moved entry, and successful acceptance appends a fresh actual session ordinal. These are full token-content statements rather than availability bits. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame
open BeaconcryptCore.Refinement
variable {Token : Type}

/-- Every live token after a callback was retained verbatim or was created at that callback's fresh returned handle. -/
structure Extension (before after : List (Option Token)) (introduced : Option Nat) : Prop where
  length_le : before.length ≤ after.length
  inherited : ∀ handle token, after[handle]? = some (some token) →
    before[handle]? = some (some token) ∨ introduced = some handle
  fresh : ∀ handle, introduced = some handle → handle = before.length ∧ after.length = before.length + 1

private theorem unchanged (before : List (Option Token)) : Extension before before none :=
  ⟨Nat.le_refl _, fun _ _ found => Or.inl found, fun _ impossible => by cases impossible⟩

def acceptedHandle : RustM (Option Nat) → Option Nat
  | .ok optional => optional
  | _ => none

/-- Actual Accept success creates exactly a fresh ordinal and retains every earlier token value. -/
theorem accepted (before after : List (Option peer.ConsumedRegistration)) (reply : RustM (Option Nat))
    (shape : RegistrationNativePlatformSdkAcceptSessions.Shape before reply after) :
    Extension before after (acceptedHandle reply) := by
  cases reply with
  | fail error | div => subst after; exact unchanged before
  | ok optional => cases optional with
    | none => subst after; exact unchanged before
    | some handle =>
      obtain ⟨rfl, token, rfl⟩ := shape
      constructor
      · simp
      · intro index current found
        by_cases same : index = before.length
        · right; exact congrArg some same.symm
        · left
          have bound := (List.getElem?_eq_some_iff.mp found).1
          simp only [List.length_append, List.length_singleton] at bound
          have below : index < before.length := by omega
          simpa only [List.getElem?_append_left below] using found
      · intro index same
        have equal : before.length = index := Option.some.inj same
        exact ⟨equal.symm, by simp⟩

variable {n : Nat} {P : Type}
/-- Taking a source token changes no other registration capability and cannot replace any live value. -/
theorem taken (handle : Nat) (before : RegistrationServerFrontendCompiler.State n) :
    Extension before.sessions (RegistrationServerSdkSource.take handle before).2.sessions none := by
  constructor
  · exact Nat.le_of_eq (RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.take_length handle before).symm
  · intro index token found
    left
    unfold RegistrationServerSdkSource.take at found
    cases selected : before.sessions[handle]? with
    | none => simpa only [selected] using found
    | some optional => cases optional with
      | none => simpa only [selected] using found
      | some consumed =>
        have below : handle < before.sessions.length := (List.getElem?_eq_some_iff.mp selected).1
        simp only [selected] at found
        by_cases same : index = handle
        · subst index
          simp [below] at found
        · simpa only [List.getElem?_set_ne (Ne.symm same)] using found
  · intro index impossible; cases impossible

open PqxdhServerAuthExperiment (Setup Checks)
variable {I KemSK E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
attribute [local irreducible] RegistrationNativePlatformExtractedExperiment.handler
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceSeal.build
variable [primitive : AdapterSealPrimitive.Operations] [ed : AdapterInitEdPrimitive.Operations] [FrameDispatchFallback.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
variable (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (reserveRegistration reservePeer : StateT P ProbComp Bool)
variable (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "typed" => RegistrationNativePlatformExtractedExperiment.handler (n := n) setup checks wire route representation
  created source credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer


/-- The complete current Build callback retains exactly its moved token table through every subsequent failure or success. -/
theorem build_slots (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (handle : Nat) (application : Option (Slice U8)) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) × Native) × P)
    (supported : result ∈ support (((typed (.inr (.build handle application))).run before).run previous)) :
    result.1.2.server.sessions = (RegistrationServerSdkSource.take handle before.server).2.sessions := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    sealLength openLength converted functional] at supported
  dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
  simp only [bind_pure_comp] at supported
  rw [StateT.run_map, StateT.run_map, support_map] at supported
  obtain ⟨⟨⟨raw, current⟩, reachedPlatform⟩, called, same⟩ := supported
  have currentEq : current = result.1.2 := congrArg (fun output => output.1.2) same
  rw [← currentEq]
  rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at called
  obtain ⟨⟨⟨value, frontend⟩, finalPlatform⟩, reached, closed⟩ := called
  have serverEq : frontend = current.server := congrArg (fun output => output.1.2.server) closed
  rw [← serverEq]
  unfold RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformSourceBuild.buildSource at reached
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_slots (n := n) coins reservePeer
    (RegistrationNativePlatformSourceBuild.finishSource coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      (RegistrationNativePlatformSourceSeal.sealing coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) erased)
      (RegistrationNativeMldsa.owned source credential) helper writer)
    handle application before.server previous ((value, frontend), finalPlatform) reached]


def introduced : (query : RegistrationNativeRawAdapter.TypedSpec.Domain) → RegistrationNativeRawAdapter.TypedSpec.Range query → Option Nat
  | .inr (.accept _), reply => acceptedHandle reply
  | _, _ => none

/-- The exact current typed callback derives token provenance and fresh-ordinal facts internally for all success and failure outcomes. -/
theorem query (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    Extension before.server.sessions result.1.2.server.sessions (introduced query result.1.1) := by
  cases query with
  | inl coin =>
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet setup checks wire route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer sealLength openLength converted functional
      (.inl coin) trivial before previous result supported]
    exact unchanged _
  | inr command =>
    cases command
    case accept packet =>
      have shape := RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.accept setup checks wire route representation created credential
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer sealLength openLength converted functional
        packet before previous result supported
      exact accepted before.server.sessions result.1.2.server.sessions result.1.1 shape
    all_goals first
      | rw [build_slots setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
          reserveFrame erased helper writer sealLength openLength converted functional _ _ before previous result supported]
        exact taken _ before.server
      | rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet setup checks wire route representation created credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer sealLength openLength converted functional
          _ (by trivial) before previous result supported]
        exact unchanged _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.taken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.build_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.build_slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.query
