-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps
/-! The registration prefix of the run-level positive control (F-WP47b, handoff item H1).

On the endpoint's maintained clock model of the control setup, started from any actual startup packet, the client's three registration queries all succeed and are forced: Create returns owner 0, Bundle returns bytes that parse as an Init packet with its identity and key tuple, and Accept of those bytes returns session 0, whose Server token is bound to the configured Server pin. Throughout, the private initial-payload trace has no selected challenge, the dispatch clock is empty and the read history has no observations; the Server counter, pin and its empty peer store stay as startup left them. Each step is the model's own callback, projected to the control's typed native implementation (the Native module) and evaluated with the accepted S-FIX7 callback facts. No step assumes success. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed credential)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture (Packet Ready)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel (State start)
open RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership (image)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

private noncomputable abbrev cryptoI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
private noncomputable abbrev localI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
private noncomputable abbrev originalCryptoI :
    AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
private noncomputable abbrev originalLocalI :
    AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
attribute [local instance] cryptoI localI originalCryptoI originalLocalI
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept

local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration
local notation "handler" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler (controlConfiguration fixtureHmac)

variable {n : Nat}

/-- The native state of a model state. -/
abbrev nativeOf {ready : Ready (n := n)} (state : State ready) : RegistrationNativeExperiment.State n Unit
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source :=
  state.1.1.1.1.1.1.1

/-- Server facts every registration step keeps, and the empty private trace, clock and read history. -/
def Common {ready : Ready (n := n)} (state : State ready) : Prop :=
  (nativeOf state).server.control = ⟨0#u64⟩ ∧ (nativeOf state).server.pin.public_key = credential.publicKey ∧
    (∃ selected, (nativeOf state).server.world.world.1.server = some selected ∧ ∀ key, selected.records.server.peers key = none) ∧
    state.1.1.2.1.selected = none ∧ state.2 = none ∧ state.1.2.1.observations = []

/-- The model start state: no Beacon, no session, no consumed registration. -/
def Start {ready : Ready (n := n)} (state : State ready) : Prop :=
  (nativeOf state).beacons = [] ∧ (nativeOf state).server.sessions = [] ∧ (nativeOf state).server.consumed = [] ∧ Common state

/-- After Create: owner 0 exists in its fresh phase. -/
def Created {ready : Ready (n := n)} (state : State ready) : Prop :=
  (∃ owner, (nativeOf state).beacons[0]? = some owner ∧ owner.phase = .fresh) ∧
    (nativeOf state).server.sessions = [] ∧ (nativeOf state).server.consumed = [] ∧ Common state

/-- After Bundle: the bundle bytes parse as an Init packet with its identity and published key tuple. -/
def Bundled {ready : Ready (n := n)} (state : State ready) (raw : Pqxdh.Bytes) : Prop :=
  (∃ packet identity keys, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
    PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity ∧
    PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) ∧
    raw.length = 1490 ∧ (nativeOf state).server.sessions = [] ∧ (nativeOf state).server.consumed = [] ∧ Common state

/-- After Accept: session 0 holds a Server token bound to the configured Server pin. -/
def Registered {ready : Ready (n := n)} (state : State ready) : Prop :=
  (∃ token : peer.ConsumedRegistration, (nativeOf state).server.sessions[0]? = some (some token) ∧
    token.agreement.binding.server_pin = (nativeOf state).server.pin ∧
    token.agreement.pending.server_binding = (nativeOf state).server.pin.binding) ∧ Common state

/-- Every actual startup packet gives a model start state with the control credential. -/
theorem start_facts (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    ready.initial.credential = credential ∧ Start (start packet ready returned) := by
  obtain ⟨current, normal, owned, owners, _pool, sessions, consumed, counter, matching, _configured, selected, found, vacant, _known⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields fixtureTag fixtureHmac packet
  have same : current = ready := Option.some.inj (normal.symm.trans returned)
  subst same
  exact ⟨owned, owners, sessions, consumed, counter, matching, ⟨selected, found, vacant⟩, rfl, rfl, rfl⟩

/-- The kept Server facts and an unchanged private selection, clock and observation list transport `Common`. -/
theorem common_step {ready : Ready (n := n)} {before after : State ready} (prior : Common before)
    (counter : (nativeOf after).server.control = (nativeOf before).server.control)
    (pin : (nativeOf after).server.pin = (nativeOf before).server.pin)
    (world : (nativeOf after).server.world.world.1.server = (nativeOf before).server.world.world.1.server)
    (chosen : after.1.1.2.1.selected = before.1.1.2.1.selected) (clock : after.2 = before.2)
    (observed : after.1.2.1.observations = before.1.2.1.observations) : Common after := by
  obtain ⟨counter0, matching, ⟨selected, found, vacant⟩, chosen0, clock0, observed0⟩ := prior
  exact ⟨counter.trans counter0, (congrArg (fun value => value.public_key) pin).trans matching,
    ⟨selected, world.trans found, vacant⟩, chosen.trans chosen0, clock.trans clock0, observed.trans observed0⟩

/-- Create on the start state returns owner 0 and leaves it fresh. -/
theorem create_reg (ready : Ready (n := n)) (bit : Bool) (before : State ready) (begun : Start before)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (result : Option Nat × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId))))).run before)) :
    result.1 = some 0 ∧ Created result.2 := by
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ before _ called
  obtain ⟨typed, reply, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.create_step
    ready.initial.created ready.initial.credential edPin mlPin keyId before.1.1.1 actual supported
  obtain ⟨owner, typedReply, present, fresh, -, -, kept⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create fixtureTag fixtureHmac
      ready.initial.created ready.initial.credential edPin mlPin keyId _ _ _ native
  obtain ⟨counter, pin, world⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query fixtureTag fixtureHmac
    ready.initial.created ready.initial.credential (.inr (.create edPin mlPin keyId)) trivial _ _ _ native
  obtain ⟨owners, sessions, consumed, common⟩ := begun
  simp only at typedReply present counter pin world
  rw [owners] at typedReply present
  refine ⟨?_, ⟨owner, present, fresh⟩, ?_, ?_, common_step common counter pin world rfl rfl rfl⟩
  · have value : actual.1 = some 0 := by
      rw [reply, typedReply]
      rfl
    exact value
  · exact (congrArg (fun fields => fields.2.2.2) kept).trans sessions
  · exact (congrArg (fun fields => fields.2.2.1) kept).trans consumed

/-- Bundle of owner 0 returns bytes that parse as an Init packet with its identity and key tuple. -/
theorem bundle_reg (ready : Ready (n := n)) (bit : Bool) (before : State ready) (made : Created before)
    (result : Option Pqxdh.Bytes × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.bundle 0))))).run before)) :
    ∃ raw, result.1 = some raw ∧ Bundled result.2 raw := by
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ before _ called
  obtain ⟨typed, reply, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.bundle_step
    ready.initial.created ready.initial.credential 0 before.1.1.1 actual supported
  obtain ⟨⟨owner, present, fresh⟩, sessions, consumed, common⟩ := made
  obtain ⟨⟨raw, typedReply⟩, kept⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle fixtureTag fixtureHmac
    ready.initial.created ready.initial.credential 0 owner _ present fresh _ _ native
  obtain ⟨counter, pin, world⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query fixtureTag fixtureHmac
    ready.initial.created ready.initial.credential (.inr (.bundle 0)) trivial _ _ _ native
  simp only at typedReply counter pin world
  have exact : ((.ok (some raw), actual.2.1.1.1.1), actual.2.1.1.1.2) ∈ support
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation fixtureTag fixtureHmac
        ready.initial.created ready.initial.credential (.inr (.bundle 0))).run (nativeOf before)).run before.1.1.1.1.1.1.2) := by
    rw [← typedReply]
    exact native
  obtain ⟨packet, identity, keys, read, identityRead, tupleRead, length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published fixtureTag fixtureHmac
      ready.initial.created ready.initial.credential 0 _ _ _ _ raw exact
  refine ⟨raw, ?_, ⟨packet, identity, keys, read, identityRead, tupleRead⟩, length, ?_, ?_,
    common_step common counter pin world rfl rfl rfl⟩
  · have value : actual.1 = some raw := by
      rw [reply, typedReply]
      rfl
    exact value
  · exact (congrArg (fun fields => fields.2.2.2) kept).trans sessions
  · exact (congrArg (fun fields => fields.2.2.1) kept).trans consumed

/-- Accept of the bundle bytes returns session 0, whose Server token is bound to the configured Server pin. -/
theorem accept_reg (ready : Ready (n := n)) (bit : Bool) (before : State ready) (raw : Pqxdh.Bytes) (bundled : Bundled before raw)
    (fits : raw.length ≤ Usize.max) (result : Option Nat × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))))).run before)) :
    result.1 = some 0 ∧ Registered result.2 := by
  obtain ⟨⟨packet, identity, keys, read, identityRead, tupleRead⟩, -, sessions, consumed, common⟩ := bundled
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ before _ called
  obtain ⟨typed, reply, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.accept_step
    ready.initial.created ready.initial.credential raw fits packet read before.1.1.1 actual supported
  obtain ⟨accepted, typedReply, live, pinned, binding⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields.operation fixtureTag fixtureHmac
      ready.initial.created ready.initial.credential packet identity keys identityRead tupleRead (nativeOf before) consumed
      before.1.1.1.1.1.1.2 ((typed, actual.2.1.1.1.1), actual.2.1.1.1.2) native
  obtain ⟨counter, pin, world⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query fixtureTag fixtureHmac
    ready.initial.created ready.initial.credential (.inr (.accept packet)) trivial _ _ _ native
  simp only at typedReply live pinned binding counter pin world
  rw [sessions] at typedReply live
  refine ⟨?_, ⟨⟨accepted⟩, live, pinned, binding⟩, common_step common counter pin world rfl rfl rfl⟩
  have value : actual.1 = some 0 := by
    rw [reply, typedReply]
    rfl
  exact value

/-- A typed callback of the control implementation for a credential equal to the control credential is one for the control credential. -/
theorem implementation_owned (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    {owned : RegistrationNativeMldsa.Credential RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source}
    (same : owned = credential) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativeExperiment.State n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (previous : Unit) (result : (RegistrationNativeRawAdapter.TypedSpec.Range query ×
      RegistrationNativeExperiment.State n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
      fixtureTag fixtureHmac created owned query).run before).run previous)) :
    result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
      fixtureTag fixtureHmac created credential query).run before).run previous) := by
  subst same
  exact supported

/-- The allowed challenge on session 0 with the control application on both sides, after a successful Accept, freezes the current carrier, records its dispatch, sets the dispatch clock at the current source position and returns the Build response `⟨encoded, 1⟩` of the newly installed Server peer 1. -/
theorem challenge_reg (ready : Ready (n := n)) (bit : Bool) (before : State ready)
    (owned : ready.initial.credential = credential) (token : peer.ConsumedRegistration)
    (live : (nativeOf before).server.sessions[0]? = some (some token))
    (pinned : token.agreement.binding.server_pin = (nativeOf before).server.pin)
    (binding : token.agreement.pending.server_binding = (nativeOf before).server.pin.binding)
    (counter : (nativeOf before).server.control = ⟨0#u64⟩) (matching : (nativeOf before).server.pin.public_key = credential.publicKey)
    (selected : PqxdhRecordLiftWorld.Server) (found : (nativeOf before).server.world.world.1.server = some selected)
    (vacant : ∀ key, selected.records.server.peers key = none) (chosen : before.1.1.2.1.selected = none)
    (result : Option PqxdhServerRegistrationPublication.Response × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inr (.build 0 RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application
        RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application)))).run before)) :
    (∃ encoded, result.1 = some ⟨encoded, 1#u64⟩) ∧
      result.2.1.1.2.1.selected = some ⟨0, RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application,
        RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application, bit,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects (controlConfiguration fixtureHmac)
          ready.initial.created ready.initial.credential before.1.1.1, before.1.1.2.1.transcript⟩ ∧
      result.2.1.1.2.2 = some before.1.1.1 ∧
      result.2.2 = some ⟨before.1.2.1.position,
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2).position, 0,
        RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application.length⟩ ∧
      result.2.1.2.1.observations = before.1.2.1.observations ∧
      ∃ current peer, (nativeOf result.2).server.world.world.1.server = some current ∧ current.records.server.peers 1#u64 = some peer := by
  have allowedChallenge : !before.1.1.2.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application := by
    rw [chosen]
    exact ⟨rfl, RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application_admissible⟩
  obtain ⟨actual, supported, value, base, trace, frozen, history, clock⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.challenge_step (controlConfiguration fixtureHmac)
      ready.initial.created ready.initial.credential bit 0 _ _ before allowedChallenge result called
  have selectedBuild : actual ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n)
      (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential
      (.inl (.inr (.build 0 (some RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application))))).run
        before.1.1.1) := by
    cases bit <;> exact supported
  obtain ⟨typed, reply, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.build_step
    ready.initial.created ready.initial.credential 0 before.1.1.1 actual selectedBuild
  replace native := implementation_owned _ owned _ _ _ _ native
  have next : pqxdh.server_next_key_id (nativeOf before).server.control = .ok (.Ok 1#u64) := by
    rw [counter]
    rfl
  obtain ⟨encoded, typedReply, current, installed, inWorld, inPeers⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild.operation fixtureTag fixtureHmac ready.initial.created
      0 token RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length (nativeOf before) live 1#u64 selected
      next pinned binding matching found (vacant 1#u64) before.1.1.1.1.1.1.2 ((typed, actual.2.1.1.1.1), actual.2.1.1.1.2) native
  simp only at typedReply inWorld
  refine ⟨⟨encoded, ?_⟩, by rw [trace]; rfl, frozen, clock, by rw [history]; rfl, current, installed, ?_, inPeers⟩
  · rw [value, reply, typedReply]
    rfl
  · show result.2.1.1.1.1.1.1.1.server.world.world.1.server = some current
    rw [base]
    exact inWorld

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.nativeOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.nativeOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Common

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Created' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Created

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Bundled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Bundled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Registered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Registered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.start_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.start_facts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.common_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.common_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.create_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.create_reg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.bundle_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.bundle_reg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.accept_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.accept_reg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.implementation_owned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.implementation_owned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.challenge_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.challenge_reg

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix
