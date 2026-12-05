-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable
import BeaconcryptCore.Computational.RegistrationNativePlatformTokenFrames
import BeaconcryptCore.Computational.RegistrationNativePlatformExtractedExperiment
/-! Actual current typed callbacks retain every token slot except successful acceptance and one-use Build consumption. The source refinements used here are the existing individual primitive representation and length contracts. No whole callback or execution equality is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private theorem native_world (work : StateT (PqxdhRecordLiftWorld.State n) ProbComp A)
    (before : Native) (result : A × Native)
    (supported : result ∈ support ((RegistrationNativeExperiment.world work).run before)) :
    result.2.server.sessions = before.server.sessions := by
  simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  rfl

private theorem ordinary_world (work : RegistrationNativePlatformOrdinaryWorld.M n P A)
    (before : Native) (previous : P) (result : (A × Native) × P)
    (supported : result ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous)) :
    result.1.2.server.sessions = before.server.sessions := by
  change result ∈ support (((fun inner =>
      (inner.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before inner.2)) <$>
      work.run before.server.world.world.1).run previous) at supported
  rw [StateT.run_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  rfl

private theorem ordinary_record (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : Native) (previous : P)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × Native) × P)
    (supported : result ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route query source).run before).run previous)) :
    result.1.2.server.sessions = before.server.sessions := by
  cases query with
  | inl query => exact ordinary_world _ before previous result supported
  | inr query =>
    rcases query with ⟨owner, query⟩
    cases query <;> cases found : before.beacons[owner]? with
    | none =>
      simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
      cases supported
      rfl
    | some selected =>
      simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
      exact ordinary_world _ before previous result supported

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
local notation "platform" => RegistrationNativePlatformExperiment.handler (n := n) coins setup checks
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) route representation created source credential
  view failure allocation reserveRegistration reservePeer erased helper writer

def Quiet : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.accept _) | .inr (.build _ _) => False
  | _ => True

/-- Every actual typed callback outside acceptance and Build preserves every token slot, including failures and stateful ordinary record routes. -/
theorem quiet (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : Quiet query)
    (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    result.1.2.server.sessions = before.server.sessions := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    sealLength openLength converted functional] at supported
  cases query with
  | inl coin =>
    have called := RegistrationNativePlatformHashReceipt.native_support coins
      ((RegistrationNativeExperiment.handler setup checks
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) route representation created source credential (.inl coin)).run before)
      result.1 previous result.2 supported
    exact native_world _ before result.1 called
  | inr command => cases command with
    | accept packet | build handle application => exact allowed.elim
    | bundle owner =>
      exact RegistrationNativePlatformTokenFrames.bundle coins setup checks representation created writer owner
        before result.1.2 previous result.2 result.1.1 supported
    | create edPin mlPin keyId | finish owner packet =>
      have called := RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported
      exact RegistrationNativeTokenTrace.beacon setup checks representation created _ before result.1 called
    | hmac key message =>
      change result ∈ support (pure ((setup.hmac.eval key message, before), previous)) at supported
      rw [mem_support_pure_iff] at supported
      cases supported
      rfl
    | hash bytes =>
      have called := RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported
      exact native_world _ before result.1 called
    | serverSend key bytes => exact ordinary_record setup wire reserveFrame route (.inl (.inl (bytes, key))) before previous result supported
    | serverRaw bytes => exact ordinary_record setup wire reserveFrame route (.inl (.inr bytes)) before previous result supported
    | beaconSend owner bytes => exact ordinary_record setup wire reserveFrame route (.inr (owner, .inl bytes)) before previous result supported
    | beaconRaw owner bytes => exact ordinary_record setup wire reserveFrame route (.inr (owner, .inr bytes)) before previous result supported

/-- An actual successful native acceptance appends exactly its returned session; every rejection preserves the table. -/
theorem accept (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (packet : registration.InitPacket) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.accept packet)) × Native) × P)
    (supported : result ∈ support (((typed (.inr (.accept packet))).run before).run previous)) :
    RegistrationNativePlatformSdkAcceptSessions.Shape before.server.sessions result.1.1 result.1.2.server.sessions := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    sealLength openLength converted functional] at supported
  dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
  rw [StateT.run_bind, StateT.run_modify, pure_bind] at supported
  rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact RegistrationNativePlatformSdkAcceptSessions.accept (n := n) coins setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks reserveRegistration
    route source.verify representation created packet before.server previous inner called

omit primitive ed [FrameDispatchFallback.Operations] in
private theorem map_apply {S X Y : Type} (observe : X → Y) (work : StateT S (StateT P ProbComp) X) (before : S) :
    (observe <$> work).run before = Prod.map observe id <$> work.run before := StateT.run_map observe work before

/-- Actual extracted Build retains the moved table through every subsequent completion effect. -/
theorem build (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (handle : Nat) (application : Option (Slice U8)) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) × Native) × P)
    (supported : result ∈ support (((typed (.inr (.build handle application))).run before).run previous)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available result.1.2.server.sessions =
      Function.update (RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available before.server.sessions) handle false := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    sealLength openLength converted functional] at supported
  dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
  simp only [bind_pure_comp] at supported
  rw [map_apply, StateT.run_map, support_map] at supported
  obtain ⟨⟨⟨raw, current⟩, reachedPlatform⟩, called, same⟩ := supported
  have currentEq : current = result.1.2 := congrArg (fun output => output.1.2) same
  rw [← currentEq]
  rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at called
  obtain ⟨⟨⟨value, frontend⟩, finalPlatform⟩, reached, closed⟩ := called
  have serverEq : frontend = current.server := congrArg (fun output => output.1.2.server) closed
  rw [← serverEq]
  unfold RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformSourceBuild.buildSource at reached
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.build (n := n) coins reservePeer
    (RegistrationNativePlatformSourceBuild.finishSource coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      (RegistrationNativePlatformSourceSeal.sealing coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) erased)
      (RegistrationNativeMldsa.owned source credential) helper writer)
    handle application before.server previous ((value, frontend), finalPlatform) reached

def availability : (query : RegistrationNativeRawAdapter.TypedSpec.Domain) →
    RegistrationNativeRawAdapter.TypedSpec.Range query → (Nat → Bool) → (Nat → Bool)
  | .inr (.accept _), reply, before =>
      RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.accepted reply before
  | .inr (.build handle _), _, before => Function.update before handle false
  | _, _, before => before

/-- The public command/reply classes determine every actual typed token-presence transition. -/
theorem query (sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (openLength : RegistrationNativeExtractedReceive.AeadLength setup.source.crypto)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (functional : RegistrationNativePlatformAuthentication.EdFunctional setup.source.crypto)
    (selected : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : Native) (previous : P)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range selected × Native) × P)
    (supported : result ∈ support (((typed selected).run before).run previous)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available result.1.2.server.sessions =
      availability selected result.1.1
        (RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available before.server.sessions) := by
  cases selected with
  | inl coin =>
    exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
      (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        sealLength openLength converted functional (.inl coin) trivial before previous result supported)
  | inr command => cases command with
    | accept packet =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.accept_shape _ _ _
        (accept setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional packet before previous result supported)
    | build handle application =>
      exact build setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        sealLength openLength converted functional handle application before previous result supported
    | create edPin mlPin keyId =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.create edPin mlPin keyId)) trivial before previous result supported)
    | bundle owner =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.bundle owner)) trivial before previous result supported)
    | finish owner packet =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.finish owner packet)) trivial before previous result supported)
    | hmac key bytes =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.hmac key bytes)) trivial before previous result supported)
    | hash bytes =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.hash bytes)) trivial before previous result supported)
    | serverSend key bytes =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.serverSend key bytes)) trivial before previous result supported)
    | serverRaw bytes =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.serverRaw bytes)) trivial before previous result supported)
    | beaconSend owner bytes =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.beaconSend owner bytes)) trivial before previous result supported)
    | beaconRaw owner bytes =>
      exact congrArg RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.available
        (quiet setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          sealLength openLength converted functional (.inr (.beaconRaw owner bytes)) trivial before previous result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.query
