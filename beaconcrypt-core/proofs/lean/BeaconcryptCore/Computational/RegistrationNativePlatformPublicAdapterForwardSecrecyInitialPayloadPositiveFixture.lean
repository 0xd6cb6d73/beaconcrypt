-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture
/-! Fixture of the run-level positive control for the initial-payload endpoint (F-WP47b).

Setup. The control setup is the F-WP47 O1 setup at one concrete HMAC: the live-disclosure control configuration `LiveDisclosureControlConfiguration.configuration fixtureHmac`, its constructor leaves `LiveDisclosureControlStartup.objects`, the source of `LiveDisclosureControlCrypto.setup fixtureHmac` (fully correct by `LiveDisclosureControlCrypto.full_correct`) and the toy KEM (functional by `PqxdhHypothesisWitness.toyFunctional`). `fixtureHmac` is the accepted F-WP37 byte-counter HMAC. The S-FIX7/F-WP37b honest-run fixture uses the tagged control configuration at the zero KEM tag; this module checks that at the zero tag the tagged configuration, its crypto and original-crypto operations and its setup are literally (by `rfl`) the O1 objects, so every run fact of that fixture applies to the O1 setup unchanged.

Adversaries. One adaptive public client drives the honest registration: Create on the published pins, Bundle, Accept of the published bundle, then the initial-payload challenge on the accepted session with the same one-byte application on both sides (the S-FIX7 default application, so the challenge is admissible and its Build is the fixture's Build), then Finish of the Beacon on the serialized Build response. It may make one live read right after Accept (before the challenge, so before the completion boundary) and one live read after Finish (after the boundary), and answers `true`. The positive adversary reads only the Server peer's current send chain after Finish. The two negative adversaries read instead, before the challenge, the first Beacon's KEM secret or the root of the accepted session's Server token. The client makes five public queries in total and at most one read, so all three respect the control budget (five queries of every public class) and the read cap one; they satisfy the endpoint's `LiveRespects` premise, and the endpoint pair applies to each of them on this setup with every premise proved (`client_lor`, `positive_lor`).

Bridges. If every supported outcome of the actual initialized run, for both bits and every actual startup packet, satisfies the endpoint's eligibility decision, then `initialEligibleGame` outputs `true` with positive probability; if every such outcome fails it, the probability is zero. The run is the endpoint's own production run (startup sampler, combined interpreter with clock, initial-payload runtime and live reads). These are reductions only; they assert no reachability. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects)
open RegistrationNativePlatformPublicAdapterForwardSecrecy (initialEligibleGame initialGuessingGame initialTargetLoss)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects publicKind)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac fixtureBudget)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "Spec" => RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec (source := controlSource) (KemSK := Unit)

/-! ### The O1 setup is the S-FIX7 tagged fixture at the zero tag -/

/-- At the zero KEM tag the tagged native crypto operations are the O1 control's. -/
theorem crypto_eq (hmac : HmacSha512) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography fixtureTag hmac = cryptography hmac := rfl

/-- At the zero KEM tag the tagged original-monad crypto operations are the O1 control's. -/
theorem original_eq (hmac : HmacSha512) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto fixtureTag hmac = originalCrypto hmac := rfl

/-- At the zero KEM tag the tagged setup (source and KEM) is the O1 control setup. -/
theorem setup_eq (hmac : HmacSha512) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup fixtureTag hmac =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac := rfl

/-- At the zero KEM tag the S-FIX7 tagged configuration is literally the O1 configuration. -/
theorem configuration_eq (hmac : HmacSha512) : Tagged fixtureTag hmac = controlConfiguration hmac := rfl

/-- The witness source of the O1 setup at the fixture HMAC is the F-WP37b fixture source. -/
theorem source_eq :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source =
      RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource := rfl

/-! ### The control client -/

/-- The one-byte application of the S-FIX7 honest Build, used as both challenge alternatives. -/
abbrev application : Slice U8 := RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload

/-- Both challenge alternatives are the same nonempty application, so the challenge is admissible. -/
theorem application_admissible :
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible application application := by
  decide

/-- The control client: Create, Bundle, Accept, an optional read before the challenge (it may name the accepted session), the challenge on the accepted session, Finish of the first Beacon on the serialized Build response, an optional read after Finish, and the answer `true`. -/
noncomputable def client (early : Nat → Option Request) (late : Option Request)
    (publication : RegistrationNativeExperiment.Public) : OracleComp Spec Bool := do
  let created : Option Nat ← (Spec).query (.inl (.inl (.inr (.create
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519).to_slice
    publication.mldsaPublic.to_slice publication.serverKeyId))))
  match created with
  | none => pure false
  | some owner =>
    let bundled : Option Pqxdh.Bytes ← (Spec).query (.inl (.inl (.inr (.bundle owner))))
    match bundled with
    | none => pure false
    | some raw =>
      if fits : raw.length ≤ Usize.max then
        let accepted : Option Nat ← (Spec).query (.inl (.inl (.inr (.accept
          (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))))
        match accepted with
        | none => pure false
        | some session =>
          match early session with
          | none => pure ()
          | some request =>
            let _ ← (Spec).query (.inr request)
            pure ()
          let response : Option PqxdhServerRegistrationPublication.Response ← (Spec).query (.inl (.inr (.build session application application)))
          match response with
          | none => pure false
          | some response =>
            if serializedFits : response.serialized.length ≤ Usize.max then
              let _ ← (Spec).query (.inl (.inl (.inr (.finish 0
                (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized serializedFits)))))
              match late with
              | none => pure true
              | some request =>
                let _ ← (Spec).query (.inr request)
                pure true
            else pure false
      else pure false

/-- The positive adversary: the honest run with one read of the Server peer's send chain after Finish. -/
noncomputable def positiveAdversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool :=
  client (fun _ => none) (some (.sendChain (.serverPeer 1#u64)))

/-- The KEM-negative adversary: the same honest run with one read of the first Beacon's KEM secret before the challenge instead. -/
noncomputable def kemAdversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool :=
  client (fun _ => some (.beacon 0 .kem)) none

/-- The token-negative adversary: the same honest run with one read of the accepted session's Server token root before the challenge instead. -/
noncomputable def tokenAdversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool :=
  client (fun session => some (.tokenRoot session)) none

/-- The control's budget: at most five queries of every public class. The client makes five public queries in total (Create, Bundle, Accept, challenge, Finish), so it respects this budget; one accept and capacity six allow the witness session. -/
def controlBudget : PqxdhDeploymentInterface.Budget := ⟨5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5⟩

/-- Every public class has cap five in the control budget. -/
theorem controlBudget_cap (kind : Fin 14) : controlBudget.cap kind = 5 := by
  fin_cases kind <;> rfl

/-- The control client makes at most five public queries on every path. -/
theorem client_public (early : Nat → Option Request) (late : Option Request) (publication : RegistrationNativeExperiment.Public) :
    (client early late publication).IsQueryBoundP (fun query => query.isLeft = true) 5 := by
  unfold client
  repeat' (first
    | exact OracleComp.isQueryBoundP_pure _ _ _
    | (refine (OracleComp.isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun reply => ?_⟩
       on_goal 2 => (try cases reply))
    | (first | (left; · simp) | (right; · simp))
    | dsimp only
    | split)

/-- The control client makes at most one live read on every path when it is given at most one read. -/
theorem client_reads (early : Nat → Option Request) (late : Option Request)
    (single : (∀ session, early session = none) ∨ late = none) (publication : RegistrationNativeExperiment.Public) :
    (client early late publication).IsQueryBoundP (fun query => query.isRight = true) 1 := by
  rcases single with quiet | rfl <;>
  · unfold client
    repeat' (first
      | exact OracleComp.isQueryBoundP_pure _ _ _
      | (refine (OracleComp.isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun reply => ?_⟩
         on_goal 2 => (try cases reply))
      | (first | (left; · simp) | (right; · simp))
      | dsimp only
      | (split
         all_goals (try (rename_i held; · simp [*] at held))))

/-- The control client respects the control budget and the read cap one when it makes at most one read. -/
theorem client_respects (early : Nat → Option Request) (late : Option Request)
    (single : (∀ session, early session = none) ∨ late = none) (publication : RegistrationNativeExperiment.Public) :
    LiveRespects (source := controlSource) (KemSK := Unit) controlBudget 1 (client early late publication) := by
  refine ⟨fun kind => ?_, client_reads early late single publication⟩
  rw [controlBudget_cap]
  refine OracleComp.IsQueryBoundP.of_imp (fun query counted => ?_) (client_public early late publication)
  cases query with
  | inl _ => rfl
  | inr _ => simp [publicKind] at counted

/-! ### The actual run and the game bridges -/

variable {n : Nat}

/-- An actual startup packet of the endpoint's physical sampler on the control setup. -/
abbrev Packet :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac)
    (controlConfiguration fixtureHmac).generator (controlConfiguration fixtureHmac).view () 0 0#u64 ())}

/-- The Ready state of an initialized control startup. -/
abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit controlSource

/-- The endpoint's actual combined run of an adversary for one bit, from the state the endpoint builds from an actual packet and its Ready state. -/
noncomputable def run {A : Type} (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A) (bit : Bool)
    (packet : Packet (n := n)) (ready : Ready (n := n)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterSourceRuntime.run
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter (controlConfiguration fixtureHmac)
      ready.initial.created bit) (adversary ready.initial.public))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready ())

/-- The endpoint's eligibility decision on the control setup. -/
noncomputable def decision (budget : PqxdhDeploymentInterface.Budget)
    (output : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output n controlSource Unit Unit Unit Bool) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source canonical budget output

/-- Every supported outcome of the endpoint eligibility game on the control setup is the decision on a supported outcome of the actual run, for some bit and actual packet with its Ready state. -/
theorem game_support (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (outcome : Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    outcome ∈ support ((initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()) →
    ∃ (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (_ : packet.val.1.ready = some ready) (output : _),
      output ∈ support (run adversary bit packet ready) ∧ decision budget output = outcome := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  intro supported
  rw [StateT.run'_eq, support_map] at supported
  obtain ⟨⟨value, after⟩, executed, rfl⟩ := supported
  unfold initialEligibleGame RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sampledProductionProfile at executed
  rw [StateT.run, mem_support_bind_iff] at executed
  obtain ⟨bit, _, executed⟩ := executed
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.productionProfile at executed
  rw [mem_support_bind_iff] at executed
  obtain ⟨packet, _sampled, following⟩ := executed
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, present⟩
  obtain ⟨ready, normal, _rest⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready fixtureTag fixtureHmac
      ⟨(⟨constructor, choice⟩, world), present⟩
  change choice = some ready at normal
  subst normal
  rw [support_map] at following
  obtain ⟨output, actual, same⟩ := following
  exact ⟨bit, ⟨(⟨constructor, some ready⟩, world), present⟩, ready, rfl, output, actual, congrArg Prod.fst same⟩

/-- Positive bridge: if every supported outcome of the actual run, for both bits and every actual packet, is eligible, then the endpoint eligibility game on the control setup outputs `true` with positive probability. -/
theorem eligible_pos_of_all (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget)
    (all : ∀ (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (_ : packet.val.1.ready = some ready) (output : _),
      output ∈ support (run adversary bit packet ready) → decision budget output = true) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    0 < 𝒟[(initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    ((initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ())
  obtain ⟨bit, packet, ready, returned, output, actual, decided⟩ := game_support adversary budget _ supported
  rw [← decided, all bit packet ready returned output actual] at supported
  exact (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp supported

/-- Zero bridge: if every supported outcome of the actual run, for both bits and every actual packet, is ineligible, then the endpoint eligibility game on the control setup never outputs `true`. -/
theorem eligible_zero_of_all (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget)
    (all : ∀ (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (_ : packet.val.1.ready = some ready) (output : _),
      output ∈ support (run adversary bit packet ready) → decision budget output = false) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    𝒟[(initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()] {true} = 0 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  by_contra nonzero
  have supported := (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mpr (pos_iff_ne_zero.mpr nonzero)
  obtain ⟨bit, packet, ready, returned, output, actual, decided⟩ := game_support adversary budget _ supported
  rw [all bit packet ready returned output actual] at decided
  cases decided

/-! ### The endpoint applies to the control adversaries (O1 at the fixture HMAC) -/

/-- The exact pair conclusion of `initial_payload_lor` on the control setup at the fixture HMAC for an adversary, at caller RNG and persistent state `()` and read cap one. -/
def Pair (adversary : RegistrationNativeExperiment.Public → OracleComp Spec Bool) (budget : PqxdhDeploymentInterface.Budget)
    (guess : RegistrationNativeExperiment.Public → Bool → Bool) (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) : Prop :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  (𝒟[(initialGuessingGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary guess).run' ()] {true} ≤
    2⁻¹ * 𝒟[(initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()] {true} +
    ∑ target, initialTargetLoss (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () () budget adversary guess fallback
      target true 1 +
    2⁻¹ * ∑ target, initialTargetLoss (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () () budget adversary guess fallback
      target false 1) ∧
  (2⁻¹ * 𝒟[(initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary).run' ()] {true} ≤
    𝒟[(initialGuessingGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () budget adversary guess).run' ()] {true} +
    ∑ target, initialTargetLoss (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () () budget adversary guess fallback
      target true 1 +
    2⁻¹ * ∑ target, initialTargetLoss (n := n) (controlConfiguration fixtureHmac) 0 0#u64 () () budget adversary guess fallback
      target false 1)

/-- O1 for the control clients: `initial_payload_lor` applies on the control setup at the fixture HMAC to every control client with at most one read, at the control budget, with every premise discharged (configuration, constructor leaves, full source correctness, functional decapsulation, live-read budget). -/
theorem client_lor (early : Nat → Option Request) (late : Option Request)
    (single : (∀ session, early session = none) ∨ late = none)
    (guess : RegistrationNativeExperiment.Public → Bool → Bool) (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    Pair (n := n) (client early late) controlBudget guess fallback := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  exact RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor (n := n) (controlConfiguration fixtureHmac) objects
    0 0#u64 () () controlBudget (client early late) guess fallback
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct fixtureHmac)
    PqxdhHypothesisWitness.toyFunctional 1 (client_respects early late single)

/-- O1 for the positive adversary. -/
theorem positive_lor (guess : RegistrationNativeExperiment.Public → Bool → Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    Pair (n := n) positiveAdversary controlBudget guess fallback :=
  client_lor _ _ (Or.inl fun _ => rfl) guess fallback


/-! ### Value guards -/

#guard_full_output_values client_lor includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.objects,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct,
  PqxdhHypothesisWitness.toyFunctional, client_respects]

#guard_full_output_values eligible_pos_of_all includes [game_support,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready]

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.crypto_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.crypto_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.original_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.original_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.setup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.setup_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.configuration_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.configuration_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.source_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application_admissible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application_admissible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.kemAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.kemAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.tokenAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.tokenAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.controlBudget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.controlBudget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.controlBudget_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.controlBudget_cap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_respects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Packet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.game_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.game_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.eligible_pos_of_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.eligible_pos_of_all

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.eligible_zero_of_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.eligible_zero_of_all

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positive_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positive_lor

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture
