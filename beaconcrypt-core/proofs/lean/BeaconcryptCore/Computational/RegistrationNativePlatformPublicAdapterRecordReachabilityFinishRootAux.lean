-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded
/-! Callback-level facts for the first half of Beacon Finish in the record reachability fixture of the deliberately insecure tagged control. First, the actual platform Finish frontend of a Beacon owner in phase InitSent, given a present decoded Response packet, consumes the InitSent capability and runs the control's mandatory Response gate: both real transcript and AD hash calls are executed and the ML-DSA verification of the control accepts, so Finish continues with the literal authenticated-response continuation on the accepted response. This program equation is lifted to the configured tagged typed runtime callback. The accepted response keeps the owner's coherent pending binding. Second, the actual indexed KEM service decapsulates any ciphertext under a present pool row to the fixed control tag, through the actual Beacon agreement callback, which is exactly the shared secret the Server's actual encapsulation callback returns; every trusted query other than key creation keeps the private key rows. Third, whenever the control's four-call registration client receives a Build reply with bytes, those bytes decode to a genuine Response packet. These are unconditional facts about the control instance: no hypothesis on the control primitives, no run, success or correspondence premise, and no new assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativeBeaconFrontend (Owner updatePhase hash)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}
local notation "M" => RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary
local notation "Native" => RegistrationNativeExperiment.State n Unit source

section Gate

/-- The authenticated Finish program: consume InitSent, run the transcript hash and the AD hash, then continue with the literal platform post-authentication continuation on the accepted response. -/
noncomputable def authenticated (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : registration.ResponsePacket) (request : registration.HashRequest)
    (adRequest : CtxRomAuth.CtxDigest → registration.HashRequest) : M (RustM (Option Pqxdh.Bytes)) := do
  updatePhase index (.aborted ⟨pending.control.expected_server_binding.identity_key_id⟩)
  let digest ← (hash request : M CtxRomAuth.CtxDigest)
  let adDigest ← (hash (adRequest digest) : M CtxRomAuth.CtxDigest)
  RegistrationNativePlatformBeaconFinish.afterAuthenticationWith setup RegistrationNativePlatformBeaconFinish.install wire index owner oneTime
    (RegistrationResponseExecutor.acceptedResponse pending packet adDigest)

/-- For a Beacon owner in InitSent and a present Response packet, the actual platform Finish frontend of the control is the authenticated Finish program: the Response gate accepts after both real hash calls. -/
theorem finish_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (packet : registration.ResponsePacket) :
    ∃ request adRequest, (RegistrationNativePlatformBeaconFinish.finish (n := n) (Auxiliary := Auxiliary) setup source wire index (some packet)).run owners =
      (authenticated setup wire index owner pending oneTime packet request adRequest).run owners := by
  obtain ⟨request, adRequest, exact⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.program (n := n) (Auxiliary := Auxiliary) setup pending packet
  refine ⟨request, adRequest, ?_⟩
  simp only [RegistrationNativePlatformBeaconFinish.finish, RegistrationNativePlatformBeaconFinish.finishWith, StateT.run_bind,
    StateT.run_get, pure_bind, found, phase]
  change ((do
      updatePhase index (.aborted ⟨pending.control.expected_server_binding.identity_key_id⟩)
      let authenticated ← simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
        (RegistrationResponseExecutor.begin pending (.Some packet))
      match authenticated with
      | .fail error => RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error)
      | .div => RegistrationNativeBeaconFrontend.abort owner *> pure .div
      | .ok (.Err (.Rejected _)) => updatePhase index (.initSent pending oneTime) *> pure (.ok none)
      | .ok (.Err (.Aborted _)) => RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)
      | .ok (.Ok accepted) => RegistrationNativePlatformBeaconFinish.afterAuthenticationWith setup RegistrationNativePlatformBeaconFinish.install wire index owner oneTime accepted) : M _).run owners = _
  rw [exact]
  simp only [authenticated, bind_assoc, pure_bind]

/-- The configured tagged typed Finish callback on a present packet, from any native state whose Beacon owner is in InitSent, is the native lifting of the authenticated Finish program. -/
theorem finish_callback (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (index : Nat) (before : Native) (owner : Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (found : before.beacons[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (packet : registration.ResponsePacket) :
    ∃ request adRequest, (implementation sharedTag hmac created owned (.inr (.finish index (some packet)))).run before =
      (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
        (RegistrationNativeExperiment.beacon (setup sharedTag hmac) checks (representation sharedTag hmac) created
          (authenticated (setup sharedTag hmac) (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
            index owner pending oneTime packet request adRequest))).run before := by
  obtain ⟨request, adRequest, exact⟩ := finish_run (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (setup sharedTag hmac)
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index before.beacons owner pending oneTime
    found phase packet
  refine ⟨request, adRequest, ?_⟩
  change (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
    (RegistrationNativeExperiment.beacon (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (RegistrationNativePlatformBeaconFinish.finish (setup sharedTag hmac) source
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index (some packet)))).run before = _
  simp only [RegistrationNativePlatformExperiment.liftNative, RegistrationNativeExperiment.beacon, StateT.run]
  simp only [StateT.run] at exact
  rw [exact]

/-- The accepted response keeps the pending control and the pending Server pin, so a coherent pending binding gives a coherent accepted response for the agreement stage. -/
theorem accepted_coherent (pending : registration.BeaconPending) (packet : registration.ResponsePacket) (digest : CtxRomAuth.CtxDigest)
    (coherent : pending.control.expected_server_binding = pending.binding.server_pin.binding) :
    (RegistrationResponseExecutor.acceptedResponse pending packet digest).control.expected_server_binding =
      (RegistrationResponseExecutor.acceptedResponse pending packet digest).binding.server_pin.binding := by
  simp only [RegistrationResponseExecutor.acceptedResponse, RegistrationResponseExecutor.completedBinding_pin]
  exact coherent

end Gate

section Kem

/-- The actual indexed KEM service of the tagged control decapsulates every ciphertext under a present private row to the fixed tag and records exactly that reply. -/
theorem pool_decapsulate (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : Native) (handle : Nat) (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (present : before.pool.keys[handle]? = some pair) (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext) :
    (RegistrationNativeExperiment.trusted (setup sharedTag hmac) checks (representation sharedTag hmac) created source
      (.inr (.inr (.inl (.decapsulate handle ciphertext))))).run before =
      pure (some sharedTag, { before with pool := PqxdhLiveKemBirth.record (.decapsulate handle ciphertext) (some sharedTag) before.pool }) := by
  simp only [RegistrationNativeExperiment.trusted, StateT.run, RegistrationNativeKemInterface.source,
    PqxdhLiveKemBirth.poolImpl, present, setup, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem,
    simulateQ_pure, pure_bind, map_pure, PqxdhRecordLiftWorld.sampled]
  rfl

/-- The actual Beacon agreement decapsulation callback, interpreted by the native trusted services with the owner's KEM row present, returns the fixed control tag as the KEM shared secret; it logs the request and changes neither the owners nor anything but the pool history. -/
theorem beacon_decapsulate (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : Native) (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (present : before.pool.keys[owner.kemHandle]? = some pair) (ciphertext : Std.Array U8 1088#usize) :
    (simulateQ (RegistrationNativeExperiment.trusted (setup sharedTag hmac) checks (representation sharedTag hmac) created source)
      (((RegistrationNativeBeaconFrontend.agreement (n := n) (setup sharedTag hmac) owner oneTime (.decapsulate (.Some ciphertext))).run owners).run env)).run before =
      pure (((.Some (PqxdhRootTableInitialization.rootArray sharedTag), owners),
        { env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.decapsulate (.Some ciphertext)) }),
        { before with pool := PqxdhLiveKemBirth.record (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext)) (some sharedTag) before.pool }) := by
  simp only [RegistrationNativeBeaconFrontend.agreement, RegistrationNativeBeaconFrontend.agreementCore,
    RegistrationNativeBeaconFrontend.primitive, RegistrationNativeBeaconFrontend.updateEnv, RegistrationNativeBeaconFrontend.kem,
    RegistrationNativeKemInterface.beacon, simulateQ_map, simulateQ_spec_query, StateT.run_bind, StateT.run_lift, StateT.run_map,
    simulateQ_bind, bind_pure_comp]
  simp only [StateT.run_modify, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
    pool_decapsulate sharedTag hmac created before owner.kemHandle pair present]
  rfl

/-- The KEM secret the Beacon decapsulates is the KEM secret the Server's actual encapsulation callback returns for any well-formed key. -/
theorem shared_secret (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (key : Std.Array U8 1184#usize) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : Native) (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (present : before.pool.keys[owner.kemHandle]? = some pair) (ciphertext : Std.Array U8 1088#usize) :
    ∃ serverCiphertext secret,
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.callbacks sharedTag hmac seed (.encapsulate (.Some key)) =
        pure (.Some (serverCiphertext, secret)) ∧
      (fun result => result.1.1.1) <$> (simulateQ (RegistrationNativeExperiment.trusted (setup sharedTag hmac) checks (representation sharedTag hmac) created source)
        (((RegistrationNativeBeaconFrontend.agreement (n := n) (setup sharedTag hmac) owner oneTime (.decapsulate (.Some ciphertext))).run owners).run env)).run
          before = pure (.Some secret) := by
  refine ⟨_, _, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.encapsulate sharedTag hmac seed key, ?_⟩
  rw [beacon_decapsulate sharedTag hmac created owner oneTime owners env before pair present ciphertext, map_pure]

private theorem sampled_support {Y : Type} (work : ProbComp Y) (state : PqxdhRecordLiftWorld.State n) (result : Y × PqxdhRecordLiftWorld.State n)
    (supported : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run state)) : result.1 ∈ support work := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at supported
  obtain ⟨inner, member, rfl⟩ := supported
  rw [← PqxdhRecordLiftWorld.countCoin_forget work state.primitive.1.uniform, support_map]
  exact ⟨inner, member, rfl⟩

/-- Every trusted native service query other than KEM key creation keeps the private KEM key rows, so a Beacon's row persists through Finish. -/
theorem keys_frame {mlSource : RegistrationNativeMldsa.Source} (generic : PqxdhServerAuthExperiment.Setup base KemSK)
    (genericChecks : PqxdhServerAuthExperiment.Checks) (converted : RegistrationServerRoleBackend.ConvertedIdentity generic)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (other : query ≠ .inr (.inr (.inl .create)))
    (before : RegistrationNativeExperiment.State n KemSK mlSource)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × RegistrationNativeExperiment.State n KemSK mlSource)
    (supported : result ∈ support ((RegistrationNativeExperiment.trusted generic genericChecks converted created mlSource query).run before)) :
    result.2.pool.keys = before.pool.keys := by
  rcases query with effect | query
  · simp only [RegistrationNativeExperiment.trusted, RegistrationNativeExperiment.world, RegistrationNativeExperiment.server,
      StateT.run, support_map] at supported
    obtain ⟨raw, _called, rfl⟩ := supported
    rfl
  · simp only [RegistrationNativeExperiment.trusted, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨raw, called, rfl⟩ := supported
    have inner := sampled_support _ _ raw called
    change raw.1.2.2.keys = before.pool.keys
    rcases query with primitive | ((_ | ⟨handle, ciphertext⟩ | handle) | key)
    · simp only [RegistrationNativeKemInterface.source, StateT.run, support_map] at inner
      obtain ⟨value, _possible, same⟩ := inner
      rw [← same]
    · exact absurd rfl other
    · simp only [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, StateT.run, support_map, bind_pure_comp] at inner
      obtain ⟨value, possible, same⟩ := inner
      rw [← same]
      revert possible
      cases before.pool.keys[handle]? <;> intro possible <;>
        (simp only [support_map] at possible; obtain ⟨answer, _, rfl⟩ := possible; rfl)
    · simp only [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, StateT.run, map_pure, support_pure,
        Set.mem_singleton_iff] at inner
      rw [inner]
      rfl
    · simp only [RegistrationNativeKemInterface.source, StateT.lift, bind_pure_comp, support_map] at inner
      obtain ⟨value, _possible, same⟩ := inner
      rw [← same]

end Kem

section Decoded

private theorem accept_build_decoded (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (application : Slice U8) (before : Native) (previous : Unit)
    (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program packet application)).run before).run previous))
    (assigned : U64) (raw : Pqxdh.Bytes) (reply : result.1.1 = .ok (some (assigned, raw))) :
    ∃ response, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some (RegistrationNativeWire.responsePacket response) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨accepted, _called, continued⟩ := supported
  rcases accepted with ⟨⟨acceptReply, middle⟩, platform⟩
  rcases result with ⟨⟨value, after⟩, next⟩
  dsimp only at reply
  subst reply
  have build : ∀ handle, acceptReply = .ok (some handle) → ∃ response,
      RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some (RegistrationNativeWire.responsePacket response) := by
    intro handle same
    rw [same] at continued
    simp only [simulateQ_spec_query] at continued
    obtain ⟨response, decoded, _encoded⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded.operation
      sharedTag hmac created handle (some application) assigned raw middle after platform next continued
    exact ⟨response, decoded⟩
  revert continued
  rcases acceptReply with (_ | handle) | failure | _ <;> intro continued
  all_goals first
    | exact build _ rfl
    | (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at continued
       obtain ⟨⟨impossible, _⟩, _⟩ := continued
       cases impossible)

/-- Whenever the control's literal four-call registration client receives a Build reply with bytes, on any supported outcome of the configured typed runtime, those bytes decode to a genuine Response packet. -/
theorem program_decoded (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (application : Slice U8)
    (before : Native) (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId application)).run before).run previous))
    (assigned : U64) (raw : Pqxdh.Bytes) (reply : result.1.1 = .ok (some (assigned, raw))) :
    ∃ response, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some (RegistrationNativeWire.responsePacket response) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, _createCall, continued⟩ := supported
  rcases createdResult with ⟨⟨createReply, middle⟩, platform⟩
  have bundled : ∀ index, createReply = .ok (some index) → ∃ response,
      RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some (RegistrationNativeWire.responsePacket response) := by
    intro index same
    rw [same] at continued
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨bundleResult, _bundleCall, continued⟩ := continued
    rcases bundleResult with ⟨⟨bundleReply, middle'⟩, platform'⟩
    have built : ∀ bytes, bundleReply = .ok (some bytes) → ∃ response,
        RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some (RegistrationNativeWire.responsePacket response) := by
      intro bytes same
      rw [same] at continued
      dsimp only at continued
      revert continued
      cases RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes with
      | none =>
        intro continued
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        rw [continued] at reply
        cases reply
      | some packet =>
        intro continued
        exact accept_build_decoded sharedTag hmac created packet application middle' platform' result continued assigned raw reply
    revert continued
    rcases bundleReply with (_ | bytes) | failure | _ <;> intro continued
    all_goals first
      | exact built _ rfl
      | (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
         rw [continued] at reply
         cases reply)
  revert continued
  rcases createReply with (_ | index) | failure | _ <;> intro continued
  all_goals first
    | exact bundled _ rfl
    | (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
       rw [continued] at reply
       cases reply)

end Decoded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.authenticated
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.finish_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.finish_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.finish_callback
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.accepted_coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.accepted_coherent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.pool_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.pool_decapsulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.beacon_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.beacon_decapsulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.shared_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.shared_secret
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.keys_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.keys_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.program_decoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.program_decoded
