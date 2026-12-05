-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
/-! Query-kind certificates of the actual non-material initial-payload callbacks, used by the ideal step frame.

The ideal step frame compares the flattened actual stack in the random-replay CTX semantics on states that agree after forgetting the application plaintexts recorded by the random receive history. A random-replay raw opening returns such a plaintext, so the frame needs to know which lower queries a non-material callback can reach. This module proves, from the literal definitions and for every state and every adaptive continuation:

- the raw native parser turns every native command other than Build and Finish into typed commands other than Build and Finish (`adapter_safe`);
- every non-Build, non-Finish typed frontend callback reaches its closure only through non-material masked-backend calls and World calls (`other_safe`, `lower_safe`);
- the closure's masked backend and World reach the one-key CTX interface only through coins and public hashes, never a selected seal, a selected raw opening or a known-key request (`closure_safe`, through `client_safe` for the canonical counter-free World and `guarded_safe`, `compile_safe`, `native_safe` for its record kernels, which compute AEAD and HKDF locally).

These are syntactic facts about the executable programs: no probability, cryptographic premise or execution equality is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (WorldSpec Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Allowed coin_safe)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack (map_safe true_safe simulate_safe simulate_run_safe)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

/-- Native core commands other than Build and Finish. -/
def NativeOther : RegistrationNativeInterface.Spec.Domain → Prop
  | .inr (.build _ _) => False
  | .inr (.finish _ _) => False
  | _ => True

/-- Typed commands other than Build and Finish. -/
def TypedOther : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.build _ _) => False
  | .inr (.finish _ _) => False
  | _ => True

/-- Closure calls that are a non-material masked-backend call or a World call. -/
def CloseOther : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain → Prop
  | .inl (.inl _) => True
  | .inr (.inl _) => True
  | _ => False

/-- The raw native parser forwards every native command other than Build and Finish as a typed command other than Build and Finish, or refuses before any typed call. -/
theorem adapter_safe (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain)
    (other : NativeOther query) : AllQueriesSatisfy (RegistrationNativeRawAdapter.adapter wire query) TypedOther := by
  rcases query with coin | command
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · cases command with
    | create edPin mlPin keyId =>
      simp only [RegistrationNativeRawAdapter.adapter]
      split
      · exact map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr trivial)
      · trivial
    | bundle owner => exact map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr trivial)
    | accept raw =>
      simp only [RegistrationNativeRawAdapter.adapter]
      split
      · trivial
      · exact map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr trivial)
    | build session payload => exact other.elim
    | finish owner raw => exact other.elim
    | hmac key message => exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | hash bytes => exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | serverSend keyId plaintext => exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | serverRaw raw => exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | beaconSend owner plaintext => exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | beaconRaw owner raw => exact (allQueriesSatisfy_query_iff _ _).mpr trivial

/-- The frontend's lower embedding reaches the closure only through non-material masked-backend calls and World calls. -/
theorem lower_safe (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower (n := n) query) CloseOther := by
  rcases query with ((message | ((dropped | common) | routed)) | rest) | coin
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · trivial
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · show AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world (n := n) (KemSK := KemSK))
      (PqxdhRecordLiftInterface.coinLift coin)) CloseOther
    exact simulate_safe _ (fun _ => True) CloseOther (fun world _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
        (.inr (.inl world)) CloseOther).mpr trivial) _ (true_safe _)

variable [primitive : AdapterSealPrimitive.Operations]

/-- Every literal non-Build, non-Finish typed frontend callback reaches its closure only through non-material masked-backend calls and World calls, from every frontend state. -/
theorem other_safe (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (other : TypedOther query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) (KemSK := KemSK) setup checks wire source
      sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper
      writer selectedSlot knownKeys placeholder query).run before) CloseOther := by
  have generic : ∀ typed, AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other (n := n) (KemSK := KemSK)
      setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer typed).run before) CloseOther := fun typed =>
    map_safe _ _ _ (simulate_safe _ (fun _ => True) _ (fun query _ => lower_safe query) _ (true_safe _))
  rcases query with coin | command
  · exact generic _
  · cases command with
    | build handle application => exact other.elim
    | finish index packet => exact other.elim
    | create => exact generic _
    | bundle => exact generic _
    | accept => exact generic _
    | hmac => exact generic _
    | hash => exact generic _
    | serverSend => exact generic _
    | serverRaw => exact generic _
    | beaconSend => exact generic _
    | beaconRaw => exact generic _

omit primitive in
/-- Every source native record primitive is local or a public hash. -/
theorem native_safe (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RawCtxMixedOwner.NativeSpec.Domain) :
    AllQueriesSatisfy (PqxdhServerAuthCtxAmbient.native source writer query) Allowed := by
  rcases query with request | (input | (input | (bytes | frame)))
  · trivial
  · trivial
  · trivial
  · exact map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr trivial)
  · trivial

omit primitive in
/-- The record-kernel compiler of the counter-free World issues only coins and public hashes, from every platform state. -/
theorem compile_safe (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve query).run before)
      Allowed := by
  rcases query with request | (input | (input | (bytes | frame)))
  · exact allQueriesSatisfy_bind (native_safe source _ _) fun _ => trivial
  · exact allQueriesSatisfy_bind (native_safe source _ _) fun _ => trivial
  · exact allQueriesSatisfy_bind (native_safe source _ _) fun _ => trivial
  · exact allQueriesSatisfy_bind (native_safe source _ _) fun _ => trivial
  · exact coin_safe _

omit primitive in
/-- Every guarded counter-free World callback, including refusals, Server and Beacon record routing and administrative effects, issues only coins and public hashes. -/
theorem guarded_safe (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) (previous : P) :
    AllQueriesSatisfy (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route query).run
      before).run previous) Allowed := by
  have records : ∀ {X : Type} (work : OracleComp RawCtxMixedOwner.NativeSpec X) (state : P),
      AllQueriesSatisfy ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile setup.source reserve) work).run
        state) Allowed := fun work state =>
    simulate_run_safe _ (fun _ => True) _ (fun query _ state => compile_safe setup.source reserve query state) work (true_safe _) state
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded
  cases refused : CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell before) with
  | some reply =>
    simp only [StateT.run, refused]
    exact allQueriesSatisfy_pure _ _
  | none =>
    simp only [StateT.run, refused]
    rcases query with created | effect | (input | raw) | ⟨owner, (plaintext | raw)⟩
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld]
      cases before.server <;> exact allQueriesSatisfy_pure _ _
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork]
      exact allQueriesSatisfy_bind
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.effects_safe effect before) fun _ => trivial
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep]
      cases before.server with
      | none => exact allQueriesSatisfy_pure _ _
      | some server => exact allQueriesSatisfy_bind (records _ previous) fun _ => allQueriesSatisfy_pure _ _
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep]
      cases before.server with
      | none => exact allQueriesSatisfy_pure _ _
      | some server => exact allQueriesSatisfy_bind (records _ previous) fun _ => allQueriesSatisfy_pure _ _
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep]
      cases before.owners[owner]? with
      | none => exact allQueriesSatisfy_pure _ _
      | some phase => exact allQueriesSatisfy_bind (records _ previous) fun _ => allQueriesSatisfy_pure _ _
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep]
      cases before.owners[owner]? with
      | none => exact allQueriesSatisfy_pure _ _
      | some phase => exact allQueriesSatisfy_bind (records _ previous) fun _ => allQueriesSatisfy_pure _ _

omit primitive in
/-- The canonical counter-free World client issues only coins and public hashes, for every adaptive World program and every World state. -/
theorem client_safe (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before) Allowed := by
  apply map_safe
  apply simulate_run_safe _ (fun _ => True) _ _ work (true_safe _)
  rintro query - ⟨state, previous⟩
  exact map_safe _ _ _ (guarded_safe setup codec _ route query state previous)

omit primitive in
/-- Every masked-backend call and every World call of the actual closure issues only coins and public hashes to the one-key CTX interface, from every closure state. -/
theorem closure_safe (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain) (other : CloseOther query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar
      candidate provider nonces query).run before) Allowed := by
  rcases query with (backendQuery | demand) | (worldQuery | ctxQuery)
  · exact map_safe _ _ _ (client_safe setup codec route _ before.2)
  · exact other.elim
  · exact map_safe _ _ _ (client_safe setup codec route _ before.2)
  · exact other.elim

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.NativeOther' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.NativeOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.TypedOther' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.TypedOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.CloseOther' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.CloseOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.adapter_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.adapter_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.lower_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.lower_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.other_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.other_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.native_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.native_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.compile_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.compile_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.guarded_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.guarded_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.client_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.client_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.closure_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.closure_safe
