-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryScalarRoster
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleOwnerPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners
/-! The Beacon roster along the registration prefix of the run-level positive control (F-WP47b, handoff item H2).

On the endpoint's maintained clock model of the control setup the client's Create, Bundle and Accept leave exactly one Beacon slot in use: the native owner list has at most one entry, and its entry 0 is the Beacon that Bundle moved into its pending `InitSent` phase. Create can add at most one owner and every other callback keeps the owner count (accepted shared-platform roster receipts); Bundle of the fresh owner 0 leaves it in `InitSent` (accepted Bundle phase receipt); Accept is a Server callback and keeps every Beacon owner (accepted control receipt). No step assumes success. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed credential)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture (Packet Ready)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel (State start)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix (nativeOf Common Start Created Bundled Registered)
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

/-- The Beacon roster after Bundle: at most one owner, and owner 0 is pending in `InitSent`. -/
def Pending {ready : Ready (n := n)} (state : State ready) : Prop :=
  (nativeOf state).beacons.length ≤ 1 ∧
    ∃ owner : RegistrationNativeBeaconFrontend.Owner RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source,
      ∃ initial oneTime, (nativeOf state).beacons[0]? = some owner ∧ owner.phase = .initSent initial oneTime

/-- Create on the start state leaves at most one Beacon owner. -/
theorem create_owners (ready : Ready (n := n)) (bit : Bool) (before : State ready) (begun : Start before)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (result : Option Nat × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId))))).run before)) :
    (nativeOf result.2).beacons.length ≤ 1 := by
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ before _ called
  obtain ⟨typed, -, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.create_step
    ready.initial.created ready.initial.credential edPin mlPin keyId before.1.1.1 actual supported
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation at native
  have lengths := RegistrationNativePlatformOrdinaryScalarRoster.step_lengths (present := native)
  have empty : before.1.1.1.1.1.1.1.beacons = [] := begun.1
  rw [empty, List.length_nil] at lengths
  exact lengths.2

/-- Bundle of the fresh owner 0 keeps the owner count and leaves owner 0 pending in `InitSent`. -/
theorem bundle_pending (ready : Ready (n := n)) (bit : Bool) (before : State ready) (made : Created before)
    (single : (nativeOf before).beacons.length ≤ 1) (result : Option Pqxdh.Bytes × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.bundle 0))))).run before)) :
    Pending result.2 := by
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ before _ called
  obtain ⟨typed, -, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.bundle_step
    ready.initial.created ready.initial.credential 0 before.1.1.1 actual supported
  obtain ⟨⟨owner, present, fresh⟩, -, -, -⟩ := made
  obtain ⟨⟨raw, typedReply⟩, -⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle fixtureTag fixtureHmac
    ready.initial.created ready.initial.credential 0 owner _ present fresh _ _ native
  simp only at typedReply
  have exact : ((.ok (some raw), actual.2.1.1.1.1), actual.2.1.1.1.2) ∈ support
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation fixtureTag fixtureHmac
        ready.initial.created ready.initial.credential (.inr (.bundle 0))).run (nativeOf before)).run before.1.1.1.1.1.1.2) := by
    rw [← typedReply]
    exact native
  obtain ⟨stored⟩ := RegistrationNativePlatformBundleOwnerPhase.native_bundle (supported := exact)
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation at native
  have same := RegistrationNativePlatformOrdinaryScalarRoster.noncreate_length (query := .inr (.bundle 0))
    (notCreate := fun _ _ _ different => by cases different) (present := native)
  exact ⟨same.trans_le single, stored.current, _, _, stored.found, stored.phase⟩

/-- Accept of the bundle bytes is a Server callback and keeps the pending Beacon roster. -/
theorem accept_pending (ready : Ready (n := n)) (bit : Bool) (before : State ready) (raw : Pqxdh.Bytes) (bundled : Bundled before raw)
    (owned : ready.initial.credential = credential) (pending : Pending before)
    (fits : raw.length ≤ Usize.max) (result : Option Nat × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))))).run before)) :
    Pending result.2 := by
  obtain ⟨⟨packet, -, -, read, -, -⟩, -⟩ := bundled
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ before _ called
  obtain ⟨typed, -, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.accept_step
    ready.initial.created ready.initial.credential raw fits packet read before.1.1.1 actual supported
  replace native := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.implementation_owned _ owned _ _ _ _ native
  have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept fixtureTag fixtureHmac
    ready.initial.created packet _ _ _ native
  have owners : actual.2.1.1.1.1.beacons = (nativeOf before).beacons := kept
  obtain ⟨single, owner, initial, oneTime, found, phase⟩ := pending
  refine ⟨?_, owner, initial, oneTime, ?_, phase⟩
  · show actual.2.1.1.1.1.beacons.length ≤ 1
    rw [owners]
    exact single
  · show actual.2.1.1.1.1.beacons[0]? = some owner
    rw [owners]
    exact found


/-- One simulated query followed by a continuation: the supported outcome passes through a supported reply of that query. -/
theorem query_bind {ι : Type} {spec : OracleSpec ι} {σ β : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (query : ι) (next : spec.Range query → OracleComp spec β) (before : σ) (result : β × σ)
    (supported : result ∈ support ((simulateQ impl (spec.query query >>= next)).run before)) :
    ∃ middle : spec.Range query × σ, middle ∈ support ((impl query).run before) ∧
      result ∈ support ((simulateQ impl (next middle.1)).run middle.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  exact supported

/-- A simulated `pure` returns its value and keeps the state. -/
theorem pure_run {ι : Type} {spec : OracleSpec ι} {σ β : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (value : β) (before : σ) (result : β × σ)
    (supported : result ∈ support ((simulateQ impl (pure value : OracleComp spec β)).run before)) : result = (value, before) := by
  simpa only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] using supported

/-- A Bundle of 1490 bytes fits a public slice. -/
theorem bundle_fits (raw : Pqxdh.Bytes) (length : raw.length = 1490) : raw.length ≤ Usize.max := by
  have bound : (1490 : Nat) ≤ Usize.max := by
    cases System.Platform.numBits_eq with
    | inl bits => simp [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
    | inr bits => simp [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  omega

/-- What the client does after the challenge: nothing (no response, or a response that does not fit), or Finish of Beacon 0 on the serialized response, followed by the optional late read. -/
def Tail (ready : Ready (n := n)) (bit : Bool) (late : Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option PqxdhServerRegistrationPublication.Response) (after final : State ready) : Prop :=
  final = after ∨ ∃ response fits finished, reply = some response ∧
    finished ∈ support ((handler ready.initial.created ready.initial.credential bit (.inl (.inl (.inr (.finish 0
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits)))))).run after) ∧
    match late with
    | none => final = finished.2
    | some request => ∃ value, (value, final) ∈ support ((handler ready.initial.created ready.initial.credential bit (.inr request)).run finished.2)

/-- The client's run on the clock model, for every actual startup: Create, Bundle and Accept succeed (session 0, Server token bound, one pending Beacon), the optional early read changes only the read history, then the challenge runs on session 0 and the tail follows. -/
theorem client_run (early : Nat → Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (late : Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (bit : Bool) (packet : Packet (n := n))
    (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) (result : Bool × State ready)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.modelRun
      (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client early late) bit packet ready returned)) :
    ready.initial.credential = credential ∧
    ∃ (accepted between : State ready) (challenged : Option PqxdhServerRegistrationPublication.Response × State ready),
      Registered accepted ∧ Pending accepted ∧ between.1.1 = accepted.1.1 ∧ between.2 = accepted.2 ∧
      between.1.2.1 = (early 0).elim accepted.1.2.1 (fun request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
        (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential request
          (nativeOf accepted)) accepted.1.2.1) ∧
      challenged ∈ support ((handler ready.initial.created ready.initial.credential bit
        (.inl (.inr (.build 0 RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application
          RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application)))).run between) ∧
      Tail ready bit late challenged.1 challenged.2 result.2 := by
  obtain ⟨owned, begun⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.start_facts packet ready returned
  refine ⟨owned, ?_⟩
  change result ∈ support ((simulateQ (handler ready.initial.created ready.initial.credential bit)
      (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client early late ready.initial.public)).run
      (start packet ready returned)) at supported
  unfold RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client at supported
  generalize (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize
    ready.initial.public.identity.ed25519) = edPin at supported
  obtain ⟨⟨createValue, createState⟩, createCall, supported⟩ := query_bind (supported := supported)
  obtain ⟨createReply, made⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.create_reg
    ready bit _ begun _ _ _ _ createCall
  have single := create_owners ready bit _ begun _ _ _ _ createCall
  simp only at createReply
  subst createReply
  simp only at supported
  obtain ⟨⟨bundleValue, bundleState⟩, bundleCall, supported⟩ := query_bind (supported := supported)
  obtain ⟨raw, bundleReply, bundled⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.bundle_reg
    ready bit _ made _ bundleCall
  have pending := bundle_pending ready bit _ made single _ bundleCall
  have fits := bundle_fits raw bundled.2.1
  simp only at bundleReply
  subst bundleReply
  simp only [dite_eq_left fits] at supported
  obtain ⟨⟨acceptValue, acceptState⟩, acceptCall, supported⟩ := query_bind (supported := supported)
  obtain ⟨acceptReply, registered⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.accept_reg
    ready bit _ raw bundled fits _ acceptCall
  have pendingAccepted := accept_pending ready bit _ raw bundled owned pending fits _ acceptCall
  simp only at acceptReply
  subst acceptReply
  simp only at supported
  cases early0 : early 0 with
  | none =>
    simp only [early0] at supported
    obtain ⟨⟨respValue, respState⟩, challengeCall, supported⟩ := query_bind (supported := supported)
    refine ⟨acceptState, acceptState, (respValue, respState), registered, pendingAccepted, rfl, rfl, rfl, challengeCall, ?_⟩
    · rcases respValue with _ | response
      · exact Or.inl (congrArg Prod.snd (pure_run (supported := supported)))
      · simp only at supported
        by_cases serializedFits : response.serialized.length ≤ Usize.max
        · simp only [dite_eq_left serializedFits] at supported
          obtain ⟨finished, finishCall, supported⟩ := query_bind (supported := supported)
          refine Or.inr ⟨response, serializedFits, finished, rfl, finishCall, ?_⟩
          cases late with
          | none =>
            simp only at supported
            have same := pure_run (supported := supported)
            show result.2 = finished.2
            rw [same]
          | some request =>
            obtain ⟨⟨value, state⟩, readCall, supported⟩ := query_bind (supported := supported)
            have same := pure_run (supported := supported)
            exact ⟨value, by rw [same]; exact readCall⟩
        · simp only [dite_eq_right serializedFits] at supported
          exact Or.inl (congrArg Prod.snd (pure_run (supported := supported)))
  | some request =>
    simp only [early0] at supported
    obtain ⟨⟨readValue, readState⟩, readCall, supported⟩ := query_bind (supported := supported)
    obtain ⟨-, base, history, clock⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.read_step
      (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit request acceptState _ readCall
    obtain ⟨⟨respValue, respState⟩, challengeCall, supported⟩ := query_bind (supported := supported)
    refine ⟨acceptState, readState, (respValue, respState), registered, pendingAccepted, base, clock, history, challengeCall, ?_⟩
    · rcases respValue with _ | response
      · exact Or.inl (congrArg Prod.snd (pure_run (supported := supported)))
      · simp only at supported
        by_cases serializedFits : response.serialized.length ≤ Usize.max
        · simp only [dite_eq_left serializedFits] at supported
          obtain ⟨finished, finishCall, supported⟩ := query_bind (supported := supported)
          refine Or.inr ⟨response, serializedFits, finished, rfl, finishCall, ?_⟩
          cases late with
          | none =>
            simp only at supported
            have same := pure_run (supported := supported)
            show result.2 = finished.2
            rw [same]
          | some request =>
            obtain ⟨⟨value, state⟩, readCall, supported⟩ := query_bind (supported := supported)
            have same := pure_run (supported := supported)
            exact ⟨value, by rw [same]; exact readCall⟩
        · simp only [dite_eq_right serializedFits] at supported
          exact Or.inl (congrArg Prod.snd (pure_run (supported := supported)))


/-- The tail keeps the dispatch clock and the frozen carrier and only adds read observations. -/
theorem tail_later (ready : Ready (n := n)) (bit : Bool) (late : Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option PqxdhServerRegistrationPublication.Response) (after final : State ready) (tail : Tail ready bit late reply after final) :
    final.2 = after.2 ∧ final.1.1.2.2 = after.1.1.2.2 ∧
      ∀ entry, entry ∈ after.1.2.1.observations → entry ∈ final.1.2.1.observations := by
  rcases tail with rfl | ⟨response, fits, finished, -, finishCall, rest⟩
  · exact ⟨rfl, rfl, fun _ present => present⟩
  · obtain ⟨actual, -, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
      (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ after _ finishCall
    cases late with
    | none =>
      change final = _ at rest
      subst rest
      exact ⟨rfl, rfl, fun _ present => present⟩
    | some request =>
      obtain ⟨value, readCall⟩ := rest
      obtain ⟨-, base, history, clock⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.read_step
        (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit request _ _ readCall
      refine ⟨clock, congrArg (fun current => current.2.2) base, fun entry present => ?_⟩
      rw [history]
      exact List.mem_append_left _ present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.Pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.Pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.create_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.create_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.bundle_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.bundle_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.accept_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.accept_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.query_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.query_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.pure_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.pure_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.bundle_fits' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.bundle_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.Tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.Tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.client_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.tail_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.tail_later
