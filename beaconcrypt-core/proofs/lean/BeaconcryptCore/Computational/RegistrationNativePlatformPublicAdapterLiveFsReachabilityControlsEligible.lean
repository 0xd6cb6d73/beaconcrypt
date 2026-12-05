-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies
/-! Positive and ancestor controls of the live forward-secrecy theorem on the honest fixture run (S7). The run is the root/test-instrumented record reachability control run with the Test at the tested position (Beacon to Server: sequence 2, Server to Beacon: sequence 3), from every actual physical initialization packet.

Positive control. With one live read of the sender's send chain after the Test, every supported outcome at the fixture primitives (the accepted F-WP37 byte-counter HMAC and toy KEM tag) satisfies the eligibility event that the final record game evaluates: the public filter accepts, the ledger recorded exactly one Test, the concrete witness exists and names the fixture target, and the target is fresh. The read history holds exactly that one observation; it returned the sender's chain one position after the tested depth of the witness's recorded birth, a descendant of the tested chain that is not among the witness's blocked values. Consequently the literal final-endpoint record game in eligibility mode outputs `true` with positive probability, in both directions. The positive control is stated at the fixture primitives because a degenerate HMAC (for example a constant one) makes every later chain equal to the blocked tested chain, so the event is empty for such primitives; this is expected, and a positive control needs only one instantiation.

Ancestor control. With an additional live read of the sender's send chain right after Finish, every supported outcome, for every toy KEM tag and every HMAC, still has the witness with the fixture target, the earlier read returned a blocked ancestor chain, and the target is not fresh. Consequently the same game on this schedule outputs `true` with probability zero, in both directions. Both controls are statements about the actual run; no premise is added beyond the fixture parameters. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac fixtureBudget testPosition
  testedDepth target sender laterReads ancestorReads)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned

/-- Later-read eligibility on the actual fixture run (positive control, run level, at the fixture primitives, both directions). On every supported outcome of the instrumented fixture run with one read of the sender's send chain after the Test, the run's single snapshot selects a recorded origin, the concrete witness with the final game's arguments and the run's full read history is some `w` naming the fixture target whose blocked values are the lineage of the tested send of that origin's birth, the read history consists of exactly one observation, the sender's send-chain read returning the chain one position after the tested depth of that birth, this chain is not blocked by `w`, and the eligibility event that the final record game evaluates (accept-all filter, fixture target) holds. -/
theorem later_read_eligible (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (packet : Packet (n := n) fixtureTag fixtureHmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) fixtureTag fixtureHmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun fixtureTag fixtureHmac
      bounds d (testPosition d) (laterReads d) packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged fixtureTag fixtureHmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel)
      (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget) (position : Nat),
      result.2.2.2 = [snapshot] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged fixtureTag fixtureHmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged fixtureTag fixtureHmac) ready.initial.created
            ready.initial.credential result.2.2) = some w ∧
      w.target = target d ∧
      w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource origin.birth (testedDepth d) ∧
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential result.2.2).observations =
        [(position, .sendChain (sender d), some (.chain (RawCtxSourceChainHandles.chainOf
          RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource id
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1)))))] ∧
      RawCtxSourceChainHandles.chainOf RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource id
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1)) ∉ w.blocked ∧
      RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential fixtureBudget) (fun _ => true) (target d) (result.1, result.2.1) result.2.2
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential result.2.2) = true := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  obtain ⟨snapshot, origin, current, listed, _handled, chosen, _associated, _depth, _chain, found⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_eq fixtureTag fixtureHmac bounds d (laterReads d)
      packet ready returned result supported
  obtain ⟨replySnapshot, replyOrigin, replyCurrent, position, replyListed, replyChosen, _replyDepth, _replyChain, history⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.later_replies fixtureTag fixtureHmac bounds d packet ready
      returned result supported
  have sameSnapshot : replySnapshot = snapshot := List.singleton_inj.mp (replyListed.symm.trans listed)
  subst sameSnapshot
  rw [chosen] at replyChosen
  simp only [Option.some.injEq, Prod.mk.injEq] at replyChosen
  obtain ⟨sameOrigin, _sameCurrent⟩ := replyChosen
  subst sameOrigin
  have single := (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.single_test fixtureTag fixtureHmac bounds d
    (laterReads d) packet ready returned result supported).1
  refine ⟨replySnapshot, origin, current,
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.expected fixtureTag fixtureHmac d origin.birth, position,
    listed, chosen, found _, rfl, rfl, ?_,
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.later_not_blocked d origin.birth, ?_⟩
  · rw [history]
    rfl
  · refine (RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff _ _ _ _ _ _).mpr
      ⟨rfl, single, _, found _, rfl, ?_⟩
    rw [history]
    exact (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.later_read_fresh d origin.birth _ rfl _ (sender d)).mpr
      (RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_empty _ _)

/-- Positive control, game level, at the fixture primitives: the literal final-endpoint record game (eligibility mode, fixture budget, accept-all filter, constant guess) on the record reachability control adversary with one later read of the sender's send chain after the Test outputs `true` with positive probability, in both directions. -/
theorem eligible_positive (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) :
    0 < 𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game (n := n) bounds d (laterReads d)] {true} := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game
  apply RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_pos_of_all fixtureTag fixtureHmac bounds
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) (laterReads d)) fixtureBudget
    (fun _ => true) (fun _ => false) false
  intro packet ready returned result supported
  obtain ⟨_snapshot, _origin, _current, w, _position, _listed, _chosen, found, aimed, _blocked, _observed, _unblocked, eligible⟩ :=
    later_read_eligible bounds d packet ready returned result supported
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision
  rw [RegistrationNativePlatformPublicAdapterLiveFsEvents.record_eq, found]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [aimed]
  exact eligible

/-- Positive control, Beacon to Server (Test at the Beacon's sequence 2, later read of the Beacon 0 send chain): the game outputs `true` with positive probability. -/
theorem eligible_positive_b2s (bounds : PqxdhDeploymentInterface.FreshBounds) :
    0 < 𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game (n := n) bounds .beaconToServer
      (laterReads .beaconToServer)] {true} :=
  eligible_positive bounds .beaconToServer

/-- Positive control, Server to Beacon (Test at the Server peer's sequence 3, later read of the Server peer 1 send chain): the game outputs `true` with positive probability. -/
theorem eligible_positive_s2b (bounds : PqxdhDeploymentInterface.FreshBounds) :
    0 < 𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game (n := n) bounds .serverToBeacon
      (laterReads .serverToBeacon)] {true} :=
  eligible_positive bounds .serverToBeacon

/-- Ancestor-read negative control, run level (both directions, every toy KEM tag and every HMAC). On every supported outcome of the instrumented fixture run with a read of the sender's send chain right after Finish followed by the later read after the Test, the concrete witness with the final game's arguments and the run's full read history is some `w` naming the fixture target, some recorded observation is a send-chain read of the sender that returned a chain blocked by `w`, and the target is not fresh. -/
theorem ancestor_read_ineligible (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac
      bounds d (testPosition d) (ancestorReads d) packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget),
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) = some w ∧
        w.target = target d ∧
        (∃ (position : Nat) (chain : ratchet.RatchetChain),
          (position, .sendChain (sender d), some (.chain chain)) ∈
            (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
              ready.initial.credential result.2.2).observations ∧
          chain ∈ w.blocked) ∧
        ¬ RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh w
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨snapshot, origin, _current, listed, _handled, chosen, _associated, _depth, _chain, found⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_eq sharedTag hmac bounds d (ancestorReads d)
      packet ready returned result supported
  obtain ⟨replySnapshot, replyOrigin, replyCurrent, earlier, later, replyListed, replyChosen, _replyDepth, _replyChain, history⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.ancestor_replies sharedTag hmac bounds d packet ready
      returned result supported
  have sameSnapshot : replySnapshot = snapshot := List.singleton_inj.mp (replyListed.symm.trans listed)
  subst sameSnapshot
  rw [chosen] at replyChosen
  simp only [Option.some.injEq, Prod.mk.injEq] at replyChosen
  obtain ⟨sameOrigin, _sameCurrent⟩ := replyChosen
  subst sameOrigin
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.expected sharedTag hmac d origin.birth, found _, rfl,
    ⟨earlier, _, ?_,
      RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_blocked (taggedSetup sharedTag hmac).source d
        origin.birth⟩, ?_⟩
  · rw [history]
    simp [RegistrationNativePlatformPublicAdapterLiveDisclosure.note]
  · rw [history]
    intro fresh
    have inner := ((RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_note _ _ _ _).mp fresh).1
    have moved := (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fresh_observations _ _
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.sendChain (sender d))
        (some (.chain (RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth
            (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.finishedDepth d)))))
        ⟨earlier, []⟩) (by rfl)).mp inner
    exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.ancestor_read_not_fresh (taggedSetup sharedTag hmac).source
      d origin.birth _ rfl _ _ moved

/-- Ancestor-read negative control, game level: the literal final-endpoint record game (eligibility mode, fixture primitives and budget, accept-all filter, constant guess) on the record reachability control adversary with the ancestor read schedule outputs `true` with probability zero, in both directions. -/
theorem ancestor_zero (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game (n := n) bounds d (ancestorReads d)] {true} = 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game
  apply RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_zero_of_all fixtureTag fixtureHmac bounds
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) (ancestorReads d)) fixtureBudget
    (fun _ => true) (fun _ => false) false
  intro packet ready returned result supported
  obtain ⟨w, found, _target, _read, stale⟩ :=
    ancestor_read_ineligible fixtureTag fixtureHmac bounds d packet ready returned result supported
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision
  rw [RegistrationNativePlatformPublicAdapterLiveFsEvents.record_eq, found]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Bool.eq_false_iff]
  intro eligible
  obtain ⟨_, _, other, otherFound, _, fresh⟩ :=
    (RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff _ _ _ _ _ _).mp eligible
  rw [found] at otherFound
  cases otherFound
  exact stale fresh

/-- Ancestor-read negative control, Beacon to Server (Test at sequence 2, read of the Beacon 0 send chain right after Finish): the game outputs `true` with probability zero. -/
theorem ancestor_zero_b2s (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game (n := n) bounds .beaconToServer
      (ancestorReads .beaconToServer)] {true} = 0 :=
  ancestor_zero bounds .beaconToServer

/-- Ancestor-read negative control, Server to Beacon (Test at sequence 3, read of the Server peer 1 send chain right after Finish): the game outputs `true` with probability zero. -/
theorem ancestor_zero_s2b (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game (n := n) bounds .serverToBeacon
      (ancestorReads .serverToBeacon)] {true} = 0 :=
  ancestor_zero bounds .serverToBeacon

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.later_read_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.later_read_eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive_b2s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive_b2s

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive_s2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive_s2b

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_read_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_read_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero_b2s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero_b2s

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero_s2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero_s2b
