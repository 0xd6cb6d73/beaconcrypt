-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame
/-! One live Server token slot cannot become available again after Build moves it. Acceptance appends fresh slots and all other actual commands preserve the token table. This deterministic origin property does not identify cryptographic root-input aliases at distinct slots. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable (available)
variable {n : Nat} {P Encoded : Type}

/-- Previously allocated absent slots remain absent, and the ordinal range grows monotonically. -/
structure Frame {Token : Type} (before after : List (Option Token)) : Prop where
  length_le : before.length ≤ after.length
  spent : ∀ handle, handle < before.length → available before handle = false → available after handle = false

private theorem frame_refl {Token : Type} (before : List (Option Token)) : Frame before before :=
  ⟨Nat.le_refl _, fun _ _ missing => missing⟩

/-- Source token frames compose along arbitrary adaptive callback histories. -/
theorem frame_trans {Token : Type} {first middle last : List (Option Token)}
    (earlier : Frame first middle) (later : Frame middle last) : Frame first last :=
  ⟨earlier.length_le.trans later.length_le, fun handle below missing =>
    later.spent handle (Nat.lt_of_lt_of_le below earlier.length_le) (earlier.spent handle below missing)⟩

/-- Actual acceptance can only append a fresh ordinal; it cannot revive any consumed old slot. -/
theorem accept_frame (before after : List (Option peer.ConsumedRegistration)) (reply : RustM (Option Nat))
    (shape : RegistrationNativePlatformSdkAcceptSessions.Shape before reply after) : Frame before after := by
  cases reply with
  | fail error | div => subst after; exact frame_refl before
  | ok optional => cases optional with
    | none => subst after; exact frame_refl before
    | some handle =>
      obtain ⟨rfl, token, rfl⟩ := shape
      constructor
      · simp
      · intro handle below missing
        simpa only [available, List.getElem?_append_left below] using missing

/-- The actual Build callback retains exactly the moved token table through every later effect. -/
theorem build_slots (coins : QueryImpl unifSpec (StateT P ProbComp)) (reserve : StateT P ProbComp Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationServerFrontendCompiler.State n) (previous : P)
    (result : (RustM (Option (U64 × Encoded)) × RegistrationServerFrontendCompiler.State n) × P)
    (supported : result ∈ support
      (((RegistrationNativePlatformCompletionSdk.build
        (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reserve)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins) finish handle application).run before).run previous)) :
    result.1.2.sessions = (RegistrationServerSdkSource.take handle before).2.sessions := by
  unfold RegistrationNativePlatformCompletionSdk.build at supported
  dsimp only [StateT.run] at supported
  cases selected : RegistrationServerSdkSource.take handle before with
  | mk optional current =>
    cases optional with
    | none =>
      simp only [selected] at supported
      change result ∈ support (pure ((.ok none, current), previous)) at supported
      rw [mem_support_pure_iff] at supported
      cases supported
      rfl
    | some token =>
      cases application with
      | none =>
        simp only [selected] at supported
        change result ∈ support (pure ((.ok none, current), previous)) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        rfl
      | some application =>
        simp only [selected] at supported
        exact RegistrationNativePlatformSdkBuildSessions.complete coins reserve finish token application current previous result supported

/-- Moving a token never reuses or removes its ordinal; future successful acceptance appends beyond it. -/
theorem take_length (handle : Nat) (before : RegistrationServerFrontendCompiler.State n) :
    (RegistrationServerSdkSource.take handle before).2.sessions.length = before.sessions.length := by
  unfold RegistrationServerSdkSource.take
  cases found : before.sessions[handle]? with
  | none => rfl
  | some optional => cases optional <;> simp only [List.length_set]

/-- Moving any token preserves every previously consumed ordinal, including failed and absent Build calls. -/
theorem take_frame (handle : Nat) (before : RegistrationServerFrontendCompiler.State n) :
    Frame before.sessions (RegistrationServerSdkSource.take handle before).2.sessions := by
  constructor
  · exact Nat.le_of_eq (take_length handle before).symm
  · intro index _below missing
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.take]
    by_cases same : index = handle
    · subst index; simp
    · simpa only [Function.update_of_ne same] using missing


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

/-- Every actual typed Build keeps all previously spent token ordinals spent, independently of later failures. -/
theorem build_frame (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (handle : Nat) (application : Option (Slice U8)) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) × Native) × P)
    (supported : result ∈ support (((typed (.inr (.build handle application))).run before).run previous)) :
    Frame before.server.sessions result.1.2.server.sessions := by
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
  rw [build_slots (n := n) coins reservePeer
    (RegistrationNativePlatformSourceBuild.finishSource coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      (RegistrationNativePlatformSourceSeal.sealing coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) erased)
      (RegistrationNativeMldsa.owned source credential) helper writer)
    handle application before.server previous ((value, frontend), finalPlatform) reached]
  exact take_frame handle before.server

/-- Every actual typed query preserves previously spent session ordinals and grows the ordinal range monotonically. -/
theorem query_frame (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    Frame before.server.sessions result.1.2.server.sessions := by
  cases query with
  | inl coin =>
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet setup checks wire route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer sealLength openLength converted functional
      (.inl coin) trivial before previous result supported]
    exact frame_refl _
  | inr command =>
    cases command
    all_goals first
      | exact accept_frame _ _ _
          (RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.accept setup checks wire route representation created credential
            view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer sealLength openLength converted functional
            _ before previous result supported)
      | exact build_frame setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
          reserveFrame erased helper writer sealLength openLength converted functional _ _ before previous result supported
      | rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet setup checks wire route representation created credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer sealLength openLength converted functional
          _ (by trivial) before previous result supported]
        exact frame_refl _

/-- Arbitrary adaptive typed execution cannot revive a consumed earlier source token. -/
theorem program_frame {A : Type}
    (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : Native) (previous : P)
    (result : (A × Native) × P)
    (supported : result ∈ support (((simulateQ typed work).run before).run previous)) :
    Frame before.server.sessions result.1.2.server.sessions := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure answer =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact frame_refl _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨current, called, continued⟩ := supported
    exact frame_trans
      (query_frame setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer sealLength openLength converted functional query before previous current called)
      (ih current.1.1 current.1.2 current.2 continued)

/-- After a live actual Build attempt, no arbitrary later adaptive source callback program can recover that successful-session token. -/
theorem build_no_revival {A : Type}
    (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (handle : Nat) (application : Option (Slice U8)) (before : Native) (previous : P)
    (live : available before.server.sessions handle = true)
    (middle : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) × Native) × P)
    (built : middle ∈ support (((typed (.inr (.build handle application))).run before).run previous))
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (result : (A × Native) × P)
    (continued : result ∈ support (((simulateQ typed work).run middle.1.2).run middle.2)) :
    available result.1.2.server.sessions handle = false := by
  have below : handle < before.server.sessions.length := by
    by_contra outside
    have missing := List.getElem?_eq_none (by omega : before.server.sessions.length ≤ handle)
    simp only [available, missing, Option.join_none, Option.isSome_none, Bool.false_eq_true] at live
  have moved := RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.build setup checks wire route representation created credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    sealLength openLength converted functional handle application before previous middle built
  have absent : available middle.1.2.server.sessions handle = false := by rw [moved]; simp
  have first := build_frame setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer sealLength openLength converted functional handle application before previous middle built
  exact (program_frame setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer sealLength openLength converted functional work middle.1.2 middle.2 result continued).spent handle
      (Nat.lt_of_lt_of_le below first.length_le) absent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.frame_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.frame_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.accept_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.accept_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.take_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.take_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.take_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.take_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.query_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.query_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.program_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_no_revival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenOnce.build_no_revival
