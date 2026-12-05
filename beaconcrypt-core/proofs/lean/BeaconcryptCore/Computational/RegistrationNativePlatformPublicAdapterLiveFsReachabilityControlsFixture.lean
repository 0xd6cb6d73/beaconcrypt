-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFixture
/-! Fixture of the live forward-secrecy non-vacuity controls (S1). The fixture fixes the control primitives (the accepted F-WP37 byte-counter HMAC and the toy KEM tag), a budget, the tested record position per direction, the two record owners, the tested lineage depth, the expected record target, the two read schedules (one later read of the sender's chain after the Test, and an ancestor read before the warm-up plus the later read), and the literal final-endpoint game: the live record game of the forward-secrecy skeleton in eligibility mode on the record reachability control adversary, with the accept-all filter and the constant guess. The budget is a fixture parameter only: the game does not enforce query caps, and the chosen caps cover every query of the control client and of the later continuation (one extra send and one raw receive per direction), and allow the tested depths. Two bridge lemmas connect the game to its instrumented run for any adversary: if every supported instrumented run outcome decides true then the game has positive probability of `true`, and if every outcome decides false the probability is zero. The run is the root/test-instrumented record handler started from the same actual physical packet as the honest source fixture. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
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
  RegistrationNativePlatformSourceAccept.accept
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
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev Adversary (A : Type) :=
  RegistrationNativeExperiment.Public →
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := control) (KemSK := Unit) .P) A

/-- Fixture tag: the toy KEM tag of the accepted F-WP37 control primitives. -/
abbrev fixtureTag : RootOutput := RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlTag

/-- Fixture HMAC: the accepted F-WP37 deterministic byte-counter HMAC (decision D1; a degenerate HMAC such as a constant one makes the eligibility event empty). -/
abbrev fixtureHmac : HmacSha512 := RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlHmac

/-- Fixture budget (a parameter of the witness only; the game enforces no query cap): one Create, Bundle, Accept, Build and Finish, two Server sends, one Server raw receive, two Beacon sends, one Beacon raw receive and one Test. This covers every query of the control client (one warm-up send and the Test) and of the later continuation (one extra send and one raw receive per direction). The record-send count is 5, so the allowed depths are below 7; one accept and creation capacity 2 allow the target session `(0, 0)`. -/
def fixtureBudget : PqxdhDeploymentInterface.Budget :=
  ⟨0, 1, 1, 1, 1, 1, 0, 0, 2, 1, 2, 1, 1, 0⟩

/-- The tested record position: the Beacon's second record and the Server peer's third record. -/
def testPosition : Direction → U64
  | .beaconToServer => 2#u64
  | .serverToBeacon => 3#u64

/-- The sending record owner of each direction. -/
def sender : Direction → RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner
  | .beaconToServer => .beacon 0
  | .serverToBeacon => .serverPeer 1#u64

/-- The receiving record owner of each direction. -/
def receiver : Direction → RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner
  | .beaconToServer => .serverPeer 1#u64
  | .serverToBeacon => .beacon 0

/-- The tested lineage depth (the sender's send counter just before the Test send). -/
def testedDepth : Direction → Nat
  | .beaconToServer => 1
  | .serverToBeacon => 2

/-- The tested positions are valid Test positions of the record reachability fixture. -/
theorem valid_testPosition (d : Direction) :
    RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid d (testPosition d) := by
  cases d <;> unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid testPosition <;> decide

/-- The tested depth is within the depth bound of the fixture budget. -/
theorem testedDepth_lt (d : Direction) :
    testedDepth d < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound fixtureBudget := by
  cases d <;> decide

/-- The expected record target: session `(0, 0)`, the direction and the tested depth. -/
def target (d : Direction) : RegistrationNativePlatformPublicAdapterLiveFsEvents.Target fixtureBudget :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), d, ⟨testedDepth d, testedDepth_lt d⟩⟩

/-- One later read of the sender's current chain after the Test (boundary 7, the terminal boundary). -/
def laterReads (d : Direction) : List (Nat × Request) := [(7, .sendChain (sender d))]

/-- An ancestor read of the sender's chain right after Finish (boundary 5), followed by the later read. -/
def ancestorReads (d : Direction) : List (Nat × Request) :=
  [(5, .sendChain (sender d)), (7, .sendChain (sender d))]

/-- The literal final-endpoint game of the controls: the live record game of the forward-secrecy skeleton in eligibility mode, on the record reachability control adversary with the given reads, at the fixture primitives and budget, with the accept-all filter and the constant guess. -/
noncomputable def game (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) (reads : List (Nat × Request)) :
    ProbComp Bool :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged fixtureTag fixtureHmac)
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct fixtureTag fixtureHmac)
    objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads)
    fixtureBudget (fun _ => true) (fun _ => false) () false

/-- The instrumented run of an arbitrary adversary: the root/test-instrumented record handler on the adversary, started from the same actual physical packet as the honest source fixture. -/
noncomputable def run (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) {A : Type}
    (adversary : Adversary A) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n))
    (returned : packet.val.1.ready = some ready) :
    ProbComp (A × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
    ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
    ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start sharedTag hmac packet ready returned)

/-- The run of the record reachability control adversary is the instrumented fixture run `Source.highRun`. -/
theorem run_control (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (position : U64) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    run sharedTag hmac bounds (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d position reads)
        packet ready returned =
      RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds d position reads
        packet ready returned :=
  rfl

/-- Every supported outcome of the record game is the record decision of a supported outcome of the instrumented run from some actual packet. -/
private theorem game_support (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    {A : Type} (adversary : Adversary A) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool) (outcome : Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    outcome ∈ support (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      objects ensureInit (serverEd hmac) 0 0#u64 () bounds adversary budget filter guess () winning) →
    ∃ (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
      (result : A × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential),
      result ∈ support (run sharedTag hmac bounds adversary packet ready returned) ∧
      RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision (n := n) (Tagged sharedTag hmac) budget filter guess winning
        ready.initial.created ready.initial.credential ready.initial.public result = outcome := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro supported
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame at supported
  rw [support_map] at supported
  obtain ⟨⟨value, after⟩, executed, rfl⟩ := supported
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile at executed
  rw [StateT.run, mem_support_bind_iff] at executed
  obtain ⟨packet, _sampled, following⟩ := executed
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, present⟩
  obtain ⟨ready, normal, _rest⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready sharedTag hmac ⟨(⟨constructor, choice⟩, world), present⟩
  change choice = some ready at normal
  subst normal
  rw [support_map] at following
  obtain ⟨result, actual, same⟩ := following
  exact ⟨⟨(⟨constructor, some ready⟩, world), present⟩, ready, rfl, result, actual, congrArg Prod.fst same⟩

/-- Positive bridge: if every supported outcome of the instrumented run, from every actual packet, satisfies the record decision, then the record game outputs `true` with positive probability. -/
theorem game_pos_of_all (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    {A : Type} (adversary : Adversary A) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)
    (all : ∀ (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) result,
      result ∈ support (run sharedTag hmac bounds adversary packet ready returned) →
      letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
      letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
      letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
      letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
      RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision (n := n) (Tagged sharedTag hmac) budget filter guess winning
        ready.initial.created ready.initial.credential ready.initial.public result = true) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      objects ensureInit (serverEd hmac) 0 0#u64 () bounds adversary budget filter guess () winning] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      objects ensureInit (serverEd hmac) 0 0#u64 () bounds adversary budget filter guess () winning)
  obtain ⟨packet, ready, returned, result, actual, decided⟩ :=
    game_support sharedTag hmac bounds adversary budget filter guess winning _ supported
  rw [← decided, all packet ready returned result actual] at supported
  exact (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp supported

/-- Zero bridge: if every supported outcome of the instrumented run, from every actual packet, fails the record decision, then the record game never outputs `true`. -/
theorem game_zero_of_all (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    {A : Type} (adversary : Adversary A) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)
    (all : ∀ (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) result,
      result ∈ support (run sharedTag hmac bounds adversary packet ready returned) →
      letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
      letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
      letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
      letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
      RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision (n := n) (Tagged sharedTag hmac) budget filter guess winning
        ready.initial.created ready.initial.credential ready.initial.public result = false) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      objects ensureInit (serverEd hmac) 0 0#u64 () bounds adversary budget filter guess () winning] {true} = 0 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  by_contra nonzero
  have supported := (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mpr (pos_iff_ne_zero.mpr nonzero)
  obtain ⟨packet, ready, returned, result, actual, decided⟩ :=
    game_support sharedTag hmac bounds adversary budget filter guess winning _ supported
  rw [all packet ready returned result actual] at decided
  cases decided

/-- The fixture game is the record game on the record reachability control adversary at the fixture primitives. -/
theorem game_eq (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) (reads : List (Nat × Request)) :
    game (n := n) bounds d reads =
      letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
      letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
      letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
      letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
      RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged fixtureTag fixtureHmac)
        (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct fixtureTag fixtureHmac)
        objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds
        (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads)
        fixtureBudget (fun _ => true) (fun _ => false) () false :=
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.fixtureTag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.fixtureTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.fixtureHmac' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.fixtureHmac

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.fixtureBudget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.fixtureBudget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.testPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.testPosition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.receiver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.receiver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.testedDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.testedDepth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.valid_testPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.valid_testPosition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.testedDepth_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.testedDepth_lt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.target' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.laterReads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.laterReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.ancestorReads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.ancestorReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.run_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.run_control

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_pos_of_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_pos_of_all

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_zero_of_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_zero_of_all

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_eq
