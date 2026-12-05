-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceStart
/-! The run-level positive control (F-WP47b) on the maintained clock model of the endpoint's run.

The endpoint's actual combined run (startup state, clock, live reads, initial-payload runtime and logged dispatcher) is exactly the physical projection of the accepted maintained clock model `LiveDisclosureInitialClockModel.handler`, started at the accepted carrier `LiveDisclosureInitialLineageExecution.start` of the same actual packet (`run_model`, from the accepted `ClockModel.program` and `LineageExecution.initial_source`). The model state names every part the eligibility decision reads: the private initial-payload trace (challenge selection and pre-Build snapshot), the dispatch clock, the source event log of the logged carrier and the cumulative read history. On a projected outcome the endpoint decision is literally the original pre-Build J on that trace together with a deterministic witness decoded from trace, clock and log that is initially fresh for that history (`decision_model`).

The bridges of the fixture therefore reduce to statements about supported outcomes of the model run (`eligible_pos_of_model`, `eligible_zero_of_model`). Certificates turn run facts into the model decision: J, a decoded witness and initial freshness of the history give `true` (`decision_true`); a decoded witness together with a returned read of the challenged Beacon's KEM secret or of the linked token's root or root input gives `false` (`decision_false_of_kem`, `decision_false_of_token`, from the F-WP47 event controls). A history without observations is fresh, public queries keep freshness, and at the fixture HMAC appending the post-boundary read of `next(initialFirst)` keeps it (`fresh_empty`, `fresh_tick`, `fresh_next_read`). No reachability is asserted here. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterForwardSecrecy (initialEligibleGame)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureHmac)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture (Packet Ready run decision game_support)
open RegistrationNativePlatformPublicAdapterSourceRuntime (embed)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "Spec" => RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec (source := controlSource) (KemSK := Unit)

variable {n : Nat}

/-- The maintained clock-model state of the control run for an initialized constructor. -/
abbrev State (ready : Ready (n := n)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State (n := n) (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential

/-- The accepted maintained start state of the control run, built from the same actual packet. -/
noncomputable def start (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    State (n := n) ready :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start (controlConfiguration fixtureHmac) objects
    ensureInit (serverEd fixtureHmac) 0 0#u64 () () packet ready returned

/-- The maintained clock-model run of an adversary for one bit. -/
noncomputable def modelRun {A : Type} (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A) (bit : Bool)
    (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    ProbComp (A × State (n := n) ready) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential bit) (adversary ready.initial.public)).run (start packet ready returned)

/-- The physical projection of a model state, as the endpoint observes it. -/
noncomputable def observe {A : Type} (ready : Ready (n := n)) (result : A × State (n := n) ready) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential result.2)

/-- The endpoint's actual run is the physical projection of the maintained model run from the same packet. -/
theorem run_model {A : Type} (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A) (bit : Bool)
    (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    run adversary bit packet ready = observe ready <$> modelRun adversary bit packet ready returned := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  have source := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential bit (adversary ready.initial.public) (start packet ready returned)
  have init := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.initial_source
    (controlConfiguration fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () () packet ready returned
  unfold run
  rw [← init]
  exact source.symm

/-- The model components the eligibility decision reads: private initial-payload trace, dispatch clock, source event log of the logged carrier and cumulative read history. -/
noncomputable def modelDecision (ready : Ready (n := n)) (budget : PqxdhDeploymentInterface.Budget) (state : State (n := n) ready) :
    Bool :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  open Classical in
  RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) state.1.1.2.1 &&
    decide (∃ w, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source canonical budget
      state.1.1.2.1 state.2
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential state.1.1.1).backend.2.2 = some w ∧
      RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh w state.1.2.1)

/-- On a projected model outcome the endpoint decision is exactly the model decision. -/
theorem decision_model (ready : Ready (n := n)) (budget : PqxdhDeploymentInterface.Budget) (result : Bool × State (n := n) ready) :
    decision budget (observe ready result) = modelDecision ready budget result.2 := rfl

/-- Every supported outcome of the endpoint eligibility game on the control setup is the model decision on a supported outcome of the model run. -/
theorem game_model (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (outcome : Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    outcome ∈ support ((initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()) →
    ∃ (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
      (result : Bool × State (n := n) ready),
      result ∈ support (modelRun adversary bit packet ready returned) ∧ modelDecision ready budget result.2 = outcome := by
  intro supported
  obtain ⟨bit, packet, ready, returned, output, actual, decided⟩ := game_support adversary budget outcome supported
  rw [run_model adversary bit packet ready returned, support_map] at actual
  obtain ⟨result, inModel, rfl⟩ := actual
  exact ⟨bit, packet, ready, returned, result, inModel, decided⟩

/-- Positive bridge on the model: if every supported model outcome, for both bits and every actual packet, satisfies the model decision, the endpoint eligibility game on the control setup outputs `true` with positive probability. -/
theorem eligible_pos_of_model (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget)
    (all : ∀ (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
      (result : Bool × State (n := n) ready), result ∈ support (modelRun adversary bit packet ready returned) →
      modelDecision ready budget result.2 = true) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    0 < 𝒟[(initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()] {true} := by
  refine RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.eligible_pos_of_all adversary budget
    fun bit packet ready returned output actual => ?_
  rw [run_model adversary bit packet ready returned, support_map] at actual
  obtain ⟨result, inModel, rfl⟩ := actual
  exact (decision_model ready budget result).trans (all bit packet ready returned result inModel)

/-- Zero bridge on the model: if every supported model outcome fails the model decision, the endpoint eligibility game on the control setup never outputs `true`. -/
theorem eligible_zero_of_model (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget)
    (all : ∀ (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
      (result : Bool × State (n := n) ready), result ∈ support (modelRun adversary bit packet ready returned) →
      modelDecision ready budget result.2 = false) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    𝒟[(initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()] {true} = 0 := by
  refine RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.eligible_zero_of_all adversary budget
    fun bit packet ready returned output actual => ?_
  rw [run_model adversary bit packet ready returned, support_map] at actual
  obtain ⟨result, inModel, rfl⟩ := actual
  exact (decision_model ready budget result).trans (all bit packet ready returned result inModel)

/-! ### Certificates for the model decision -/

section certificates
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (InitialFresh)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note tick)

/-- A read history without observations is initially fresh for every witness. -/
theorem fresh_empty {budget : PqxdhDeploymentInterface.Budget}
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget) (h : History controlSource Unit)
    (empty : h.observations = []) : InitialFresh w h := by
  refine ⟨fun entry present => by simp [empty] at present, fun value _ known => ?_⟩
  simp [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known, empty] at known

/-- Public queries only advance the history position and keep initial freshness. -/
theorem fresh_tick {budget : PqxdhDeploymentInterface.Budget}
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget) (h : History controlSource Unit) :
    InitialFresh w (tick h) ↔ InitialFresh w h := Iff.rfl

/-- Positive certificate: original J on the private trace, a decoded witness and initial freshness of the read history give the model decision `true`. -/
theorem decision_true (ready : Ready (n := n)) (budget : PqxdhDeploymentInterface.Budget) (state : State (n := n) ready)
    (original : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) state.1.1.2.1 = true)
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source canonical budget
      state.1.1.2.1 state.2
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential state.1.1.1).backend.2.2) = some w)
    (fresh : InitialFresh w state.1.2.1) : modelDecision ready budget state = true := by
  simp only [modelDecision, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨original, w, found, fresh⟩

/-- Negative certificate: if the decoded witness exists and the read history contains a read that returned a value at the challenged Beacon's KEM address, the model decision is `false`. -/
theorem decision_false_of_kem (ready : Ready (n := n)) (budget : PqxdhDeploymentInterface.Budget) (state : State (n := n) ready)
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source canonical budget
      state.1.1.2.1 state.2
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential state.1.1.1).backend.2.2) = some w)
    (entry : Nat × Request × Option (Secret controlSource Unit)) (present : entry ∈ state.1.2.1.observations)
    (address : entry.2.1 = .beacon w.owner .kem) (returned : entry.2.2.isSome = true) :
    modelDecision ready budget state = false := by
  rw [Bool.eq_false_iff]
  intro held
  simp only [modelDecision, Bool.and_eq_true, decide_eq_true_eq] at held
  obtain ⟨-, other, foundOther, fresh⟩ := held
  rw [found] at foundOther
  obtain rfl := Option.some.inj foundOther
  exact RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.kem_entry_not_fresh w _ entry present
    address returned fresh

/-- Negative certificate: if the decoded witness exists and the read history contains a read that returned the root or root input of the linked Server token, the model decision is `false`. -/
theorem decision_false_of_token (ready : Ready (n := n)) (budget : PqxdhDeploymentInterface.Budget)
    (state : State (n := n) ready) (w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source canonical budget
      state.1.1.2.1 state.2
      (letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
       letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
       letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
         originalLocal fixtureHmac
       (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential state.1.1.1).backend.2.2) = some w)
    (entry : Nat × Request × Option (Secret controlSource Unit)) (present : entry ∈ state.1.2.1.observations)
    (address : entry.2.1 = .tokenRoot w.token ∨ entry.2.1 = .tokenInput w.token) (returned : entry.2.2.isSome = true) :
    modelDecision ready budget state = false := by
  rw [Bool.eq_false_iff]
  intro held
  simp only [modelDecision, Bool.and_eq_true, decide_eq_true_eq] at held
  obtain ⟨-, other, foundOther, fresh⟩ := held
  rw [found] at foundOther
  obtain rfl := Option.some.inj foundOther
  exact RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.token_entry_not_fresh w _ entry present
    address returned fresh

/-- The post-boundary chain read at the fixture HMAC: a decoded witness stays initially fresh when a send-chain read returning `next(initialFirst)` of its root is appended. -/
theorem fresh_next_read {budget : PqxdhDeploymentInterface.Budget}
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget)
    (covers : w.blocked = RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source w.root)
    (h : History controlSource Unit) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) :
    InitialFresh w (note (.sendChain owner) (some (.chain (RawCtxSourceChainHandles.chainOf
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source id
      (.next (.initialFirst (.root w.root)))))) h) ↔ InitialFresh w h :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_read_fresh w covers h owner

end certificates


/-! ### Value guards -/

#guard_full_output_values run_model includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program,
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.initial_source]

#guard_full_output_values decision_false_of_kem includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.kem_entry_not_fresh]

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.State' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.modelRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.modelRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.observe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.run_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.run_model

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.modelDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.modelDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_model

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.game_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.game_model

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_pos_of_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_pos_of_model

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_zero_of_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_zero_of_model

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_tick

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_false_of_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_false_of_kem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_false_of_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_false_of_token

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_next_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_next_read

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel
