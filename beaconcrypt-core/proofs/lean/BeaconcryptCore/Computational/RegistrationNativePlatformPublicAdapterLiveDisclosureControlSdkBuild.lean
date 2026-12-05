-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletionBegin
/-! The real SDK Build gates use pure selection of the retained full Server pin, actual live-counter lookup, complete response preflight, genuine vacant occupancy and literal peer reservation before complete source record/publication/installation. The local retained-token and vacant-peer cuts still require the initialized prefix; this file asserts no positive freshness event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion (completion)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reservePeer)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)

private theorem ad_hash_normal (pending : registration.ServerAdHash) (request : registration.HashRequest)
    (requested : pending.request = .ok request) :
    RegistrationNativePlatformServerCompletion.adHash (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (m := StateT Unit ProbComp) coins pending =
      (fun digest => pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest))) <$>
        RegistrationNativePlatformServerCompletion.capability (n := n) (Auxiliary := RegistrationServerRoleBackend.State) coins (.hash (RegistrationInputs.hashBytes request)) := by
  unfold RegistrationNativePlatformServerCompletion.adHash RegistrationNativePlatformServerCompletion.adHashWith
    RegistrationServerAdHash.runWith
  rw [requested]
  simp only [bind_pure_comp, Functor.map_map]

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem ad_hash_shape (pending : registration.ServerAdHash) (before : Server) (previous : Unit)
    (result : (RustM (core.result.Result registration.ServerInitialKdf pqxdh.ServerState) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCompletionSdk.nativeAdHash coins pending).run before).run previous)) :
    ∃ initial, result.1.1 = .ok (.Ok initial) ∧ result.1.2.world.world.1.server = before.world.world.1.server := by
  obtain ⟨request, requested⟩ : ∃ request, pending.request = .ok request := ⟨_, rfl⟩
  simp only [RegistrationNativePlatformCompletionSdk.nativeAdHash, RegistrationNativePlatformServerSdk.adHash,
    RegistrationNativePlatformServerSdk.world, ad_hash_normal pending request requested,
    StateT.run, map_apply, Functor.map_map, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  obtain ⟨initial, resumed, _candidate, _application, _digest, _consistent⟩ :=
    RegistrationAd.server_digest_completes_binding pending (RegistrationAuthenticationShared.digestArray inner.1.1)
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ inner.1 previous inner.2 called
  simp only [RegistrationWorldServerCompletion.capability, StateT.run, support_map] at actual
  obtain ⟨effect, reached, stateEq⟩ := actual
  have kept := (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.world.world.1
    (.inr (.hash (RegistrationInputs.hashBytes request))) trivial before.world.world.1 effect
    ⟨rfl, fun _ _ _ present => present⟩ reached).1
  refine ⟨initial, ?_, ?_⟩
  · simpa only [← same, Prod.map, id_eq] using resumed
  · simpa only [← same, Prod.map, id_eq, ← stateEq] using kept

/-- Every supported complete SDK Build continuation succeeds through its actual pin, size, occupancy and reservation gates, deriving its whole source record internally. -/
theorem complete (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (token : peer.ConsumedRegistration) (application : Slice U8) (one : application.val.length = 1)
    (before : Server) (identifier : U64) (selected : PqxdhRecordLiftWorld.Server)
    (next : pqxdh.server_next_key_id before.control = .ok (.Ok identifier))
    (pin : token.agreement.binding.server_pin = before.pin)
    (binding : token.agreement.pending.server_binding = before.pin.binding)
    (matching : before.pin.public_key = credential.publicKey)
    (found : before.world.world.1.server = some selected) (vacant : selected.records.server.peers identifier = none)
    (previous : Unit) (result : (RustM (Option (U64 × alloc.vec.Vec U8)) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCompletionSdk.complete
      (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
      (RegistrationNativePlatformCompletionSdk.nativePresent coins) (completion hmac codec) token application).run before).run previous)) :
    ∃ encoded, result.1.1 = .ok (some (identifier, encoded)) ∧ ∃ current peer,
      result.1.2.world.world.1.server = some current ∧ current.records.server.peers identifier = some peer := by
  have below : before.control.last_key_id ≠ core.num.U64.MAX := by
    intro exhausted
    simp only [pqxdh.server_next_key_id, exhausted, ite_true] at next
    cases next
  obtain ⟨initial, began, _application, _binding⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletionBegin.begin before.control before.pin token.agreement application one below pin binding
  have prepared := (RegistrationAd.server_ad_origin before.control before.pin .Available token.agreement application initial began).2.2.2
  have initialNext := (PeerOwnership.prepared_candidate_allocation before.control token.agreement.pending
    before.pin.binding .Available initial.candidate prepared).2.2
  have sameId : initial.candidate.key_id = identifier := core.result.Result.Ok.inj (RustM.ok.inj (initialNext.symm.trans next))
  have pinRun : (RegistrationNativePlatformSourceBuild.pin coins).run before = pure (.ok (.Some before.pin), before) :=
    RegistrationNativePlatformSourceBuild.pin_exact coins before
  let lookup : peer.CompletionLookup := ⟨before.control, before.pin, token, application, identifier⟩
  have lookupRun : peer.begin_completion_lookup before.control before.pin token application = .ok (.Ok lookup) :=
    PeerOwnership.completion_lookup_begin_next before.control before.pin token application identifier next
  have resumed : lookup.resume false = .ok (.Ok initial) := began
  have lookupId : lookup.key_id = identifier := rfl
  rw [RegistrationNativePlatformCompletionSdk.complete_run, pinRun, pure_bind] at supported
  simp only [RegistrationNativePlatformCompletionSdk.afterPin, lookupRun, PeerOwnership.completion_lookup_request, lookupId,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight.one application one identifier, ite_true,
    StateT.run_bind] at supported
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.vacant identifier before selected
    (by exact found) vacant, StateT.run_pure, pure_bind] at supported
  simp only [RegistrationNativePlatformCompletionSdk.afterOccupancy, resumed, StateT.run_bind,
    mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨adInitial, reply, serverFrame⟩ := ad_hash_shape initial
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.after identifier before) previous hashed called
  have hashCalled : ((.ok (.Ok adInitial), hashed.1.2), hashed.2) ∈ support
      (((RegistrationNativePlatformServerSdk.adHash coins initial).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.after identifier before)).run previous) := by
    simpa only [RegistrationNativePlatformCompletionSdk.nativeAdHash, ← reply, Prod.mk.eta] using called
  obtain ⟨digest, hashResume⟩ := RegistrationNativePlatformServerSdk.adHash_resume_receipt coins initial
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.after identifier before)
    hashed.1.2 previous hashed.2 adInitial hashCalled
  have admission : RegistrationAd.ServerAdmission before.control before.pin .Available token.agreement application adInitial :=
    ⟨initial, digest, began, hashResume⟩
  obtain ⟨actual, actualResume, actualCandidate, _app, _digest, _consistent⟩ :=
    RegistrationAd.server_digest_completes_binding initial digest
  have sameInitial : actual = adInitial := core.result.Result.Ok.inj (RustM.ok.inj (actualResume.symm.trans hashResume))
  have candidate : adInitial.candidate = initial.candidate := by simpa only [sameInitial] using actualCandidate
  rw [reply] at continued
  simp only [StateT.run_bind, StateT.run_lift, reservePeer, pure_bind, ite_true] at continued
  obtain ⟨encoded, returned, _control, current, peer, currentFound, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion.fromInitial hmac codec before.control before.pin
      .Available token.agreement application adInitial admission one (by simpa only [pin] using matching)
      hashed.1.2 selected (by simpa only [serverFrame, RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.after, PqxdhRecordLiftWorld.chargeEffect] using found)
      (by simpa only [candidate, sameId] using vacant) hashed.2 result continued
  exact ⟨encoded, by simpa only [candidate, sameId] using returned, current, peer, currentFound,
    by simpa only [candidate, sameId] using installed⟩


/-- Taking the actual live handle precedes every source gate; the consumed capability then yields the genuinely installed response. -/
theorem build (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (handle : Nat) (token : peer.ConsumedRegistration) (application : Slice U8) (one : application.val.length = 1)
    (before : Server) (live : before.sessions[handle]? = some (some token))
    (identifier : U64) (selected : PqxdhRecordLiftWorld.Server)
    (next : pqxdh.server_next_key_id before.control = .ok (.Ok identifier))
    (pin : token.agreement.binding.server_pin = before.pin)
    (binding : token.agreement.pending.server_binding = before.pin.binding)
    (matching : before.pin.public_key = credential.publicKey)
    (found : before.world.world.1.server = some selected) (vacant : selected.records.server.peers identifier = none)
    (previous : Unit) (result : (RustM (Option (U64 × alloc.vec.Vec U8)) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCompletionSdk.build
      (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
      (RegistrationNativePlatformCompletionSdk.nativePresent coins) (completion hmac codec) handle (some application)).run before).run previous)) :
    ∃ encoded, result.1.1 = .ok (some (identifier, encoded)) ∧ ∃ current peer,
      result.1.2.world.world.1.server = some current ∧ current.records.server.peers identifier = some peer := by
  simp only [RegistrationNativePlatformCompletionSdk.build, StateT.run, RegistrationServerSdkSource.take_live handle token before live] at supported
  exact complete hmac codec token application one {before with sessions := before.sessions.set handle none} identifier selected
    next pin binding matching found vacant previous result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild.build
