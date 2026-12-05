-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration
/-! The first half of Beacon Finish in the record reachability fixture of the deliberately insecure tagged control, on the actual registration-prefix outcomes. Every supported outcome of the actual startup and ordinary source execution of the honest registration prefix (S-FIX2) is ready for Finish: the Build bytes the adversary received decode, through the adapter's own Response reader, to a genuine Response packet, and Beacon 0 is in InitSent with a coherent pending binding, its prekey relation and its KEM row. On that outcome, Beacon 0's Finish on exactly those bytes, executed by the configured tagged typed runtime callback, is the native lifting of the authenticated Finish program: InitSent is consumed, the transcript and AD hash calls run and the mandatory ML-DSA Response gate of the control accepts, and the accepted response is coherent. Beacon 0's KEM decapsulation inside that Finish, from the reached pool or any later state with the same key rows, returns the fixed control tag, which is the shared secret the Server's encapsulation callback returns. These are unconditional facts about the control instance; they add no hypothesis on the control primitives and no run, success or correspondence premise. The Beacon-side agreement and root equality with the Server's root are not stated here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration (outcomes)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux (authenticated)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run

local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "Ledger" => RegistrationNativeLedger.State
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Response" => PqxdhServerRegistrationPublication.Response
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The registration-prefix outcome is ready for Finish: the adversary holds Build bytes for peer 1 that the adapter's Response reader decodes to a genuine Response packet, and Beacon 0 is in InitSent with its coherent pending binding, its prekey/scalar relation and its matching KEM row. -/
def Finishable (sharedTag : RootOutput) (hmac : HmacSha512) (outcome : Option (((Option Response × Ledger) × Native) × Unit)) : Prop :=
  ∃ result, outcome = some result ∧ ∃ encoded response owner pending oneTime pair,
    result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧
    RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
    result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
    pending.control.expected_server_binding = pending.binding.server_pin.binding ∧
    owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).dh.publicKey owner.prekeyScalar) ∧
    result.1.2.pool.keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic

private theorem response_inversion (reply : RustM (Option (U64 × Pqxdh.Bytes))) (encoded : Pqxdh.Bytes) (keyId : U64)
    (same : RegistrationNativeRawAdapter.responseOption reply = some ⟨encoded, keyId⟩) : reply = .ok (some (keyId, encoded)) := by
  rcases reply with (_ | ⟨assigned, bytes⟩) | failure | _
  all_goals simp only [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption, Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq, PqxdhServerRegistrationPublication.Response.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  rfl

/-- Every supported outcome of the actual registration-prefix execution is ready for Finish; no starting state, success or correspondence premise is supplied. -/
theorem prefix_finishable (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (outcome : Option (((Option Response × Ledger) × Native) × Unit))
    (supported : outcome ∈ support (outcomes (n := n) sharedTag hmac bounds)) : Finishable sharedTag hmac outcome := by
  obtain ⟨reachedResult, reachedEq, ⟨encoded, reply, _installed⟩, owner, pending, oneTime, pair, found, phase, coherent, prekey, row, key⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_reached sharedTag hmac bounds outcome supported
  refine ⟨reachedResult, reachedEq, encoded, ?_⟩
  unfold outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, rfl, owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨result, called, same⟩ := continued
  have sameResult : reachedResult = result := Option.some.inj (reachedEq.symm.trans same)
  subst sameResult
  have projected : ((reachedResult.1.1.1, reachedResult.1.2), reachedResult.2) ∈ support
      (((simulateQ (implementation sharedTag hmac initial.created initial.credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))).run
            initial.state).run ()) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary sharedTag hmac initial.created initial.credential bounds .P
      (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state (),
      support_map]
    exact Set.mem_image_of_mem _ called
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled, simulateQ_map, StateT.run_map, StateT.run_map,
    support_map] at projected
  obtain ⟨typed, typedCall, typedEq⟩ := projected
  have value : RegistrationNativeRawAdapter.responseOption typed.1.1 = reachedResult.1.1.1 := congrArg (fun entry => entry.1.1) typedEq
  rw [reply] at value
  have typedOwned := typedCall
  rw [owned] at typedOwned
  obtain ⟨response, decoded⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.program_decoded sharedTag hmac initial.created
    (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload initial.state () typed typedOwned
    1#u64 encoded (response_inversion typed.1.1 encoded 1#u64 value)
  exact ⟨response, owner, pending, oneTime, pair, reply, decoded, found, phase, coherent, prekey, row, key⟩

/-- On every supported registration-prefix outcome, Beacon 0's Finish on exactly the Build bytes the adversary received, as the raw adapter issues it to the configured tagged typed runtime, passes the mandatory Response gate: for every Server construction and credential, the callback is the native lifting of the authenticated Finish program (InitSent consumed, transcript hash, AD hash, then the post-authentication continuation on the accepted response), and every accepted response is coherent. -/
theorem finish_authenticated (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (outcome : Option (((Option Response × Ledger) × Native) × Unit))
    (supported : outcome ∈ support (outcomes (n := n) sharedTag hmac bounds)) :
    ∃ result encoded response owner pending oneTime, outcome = some result ∧ result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧
      RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
      result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
      (∀ (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential control),
        ∃ request adRequest,
          (implementation sharedTag hmac created owned (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded)))).run result.1.2 =
            (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
              (RegistrationNativeExperiment.beacon (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
                (authenticated (taggedSetup sharedTag hmac) wire 0 owner pending oneTime
                  (RegistrationNativeWire.responsePacket response) request adRequest))).run result.1.2) ∧
      ∀ digest, (RegistrationResponseExecutor.acceptedResponse pending (RegistrationNativeWire.responsePacket response) digest).control.expected_server_binding =
        (RegistrationResponseExecutor.acceptedResponse pending (RegistrationNativeWire.responsePacket response) digest).binding.server_pin.binding := by
  obtain ⟨result, rfl, encoded, response, owner, pending, oneTime, _pair, reply, decoded, found, phase, coherent, _prekey, _row, _key⟩ :=
    prefix_finishable sharedTag hmac bounds outcome supported
  refine ⟨result, encoded, response, owner, pending, oneTime, rfl, reply, decoded, found, phase, ?_, ?_⟩
  · intro created owned
    rw [decoded]
    exact RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.finish_callback sharedTag hmac created owned 0 result.1.2
      owner pending oneTime found phase (RegistrationNativeWire.responsePacket response)
  · intro digest
    exact RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.accepted_coherent pending _ digest coherent

/-- On every supported registration-prefix outcome, Beacon 0's KEM row is present, and from the reached state or any later native state with the same private key rows, Beacon 0's actual agreement decapsulation callback under the native trusted services returns the fixed control tag, which is the shared secret the Server's actual encapsulation callback returns. -/
theorem finish_decapsulates (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (outcome : Option (((Option Response × Ledger) × Native) × Unit))
    (supported : outcome ∈ support (outcomes (n := n) sharedTag hmac bounds)) :
    ∃ result owner pair, outcome = some result ∧ result.1.2.beacons[0]? = some owner ∧
      result.1.2.pool.keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic ∧
      (∀ (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 1184#usize),
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.callbacks sharedTag hmac seed (.encapsulate (.Some key)) =
          pure (.Some (PqxdhAcceptedRegistration.ciphertextArray PqxdhHypothesisWitness.zeroCiphertext, PqxdhRootTableInitialization.rootArray sharedTag))) ∧
      ∀ (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (oneTime : PqxdhJointGapDh.ScalarBytes)
        (owners : RegistrationNativeBeaconFrontend.State control)
        (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
        (later : Native) (_rows : later.pool.keys = result.1.2.pool.keys) (ciphertext : Std.Array U8 1088#usize),
        (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created control)
          (((RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime (.decapsulate (.Some ciphertext))).run
            owners).run env)).run later =
          pure (((.Some (PqxdhRootTableInitialization.rootArray sharedTag), owners),
            { env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.decapsulate (.Some ciphertext)) }),
            { later with pool := PqxdhLiveKemBirth.record (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext)) (some sharedTag) later.pool }) := by
  obtain ⟨result, rfl, _encoded, _response, owner, _pending, _oneTime, pair, _reply, _decoded, found, _phase, _coherent, _prekey, row, key⟩ :=
    prefix_finishable sharedTag hmac bounds outcome supported
  refine ⟨result, owner, pair, rfl, found, row, key, ?_, ?_⟩
  · intro seed publicKey
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.encapsulate sharedTag hmac seed publicKey
  · intro created oneTime owners env later rows ciphertext
    exact RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.beacon_decapsulate sharedTag hmac created owner oneTime owners env
      later pair (rows ▸ row) ciphertext

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.Finishable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.Finishable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.prefix_finishable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.prefix_finishable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.finish_authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.finish_authenticated
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.finish_decapsulates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.finish_decapsulates
