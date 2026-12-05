-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! Nonce gap of the initial-payload left-or-right bound.

The skeleton `InitialPayloadLorSkeleton.lor_of_hops` has a nonce hop from the per-slot game with the unfiltered nonce component (`InitialPayloadLorSlotClient.unfiltered`, in which the challenger seals the selected slot even after a repeated nonce) to the per-slot game with the checked nonce component (`checked` here, in which the challenger refuses a repeated selected nonce exactly as the ordinary one-key CTX source game does). Both games run the same key-free per-slot client `InitialPayloadLorSlotClient.slotCore`, observed through the same slot event, from the initial source state with the private nonce flag cleared, after one uniform draw of the challenger key.

- `checked_source` and `checked_decision`: the checked per-slot game is exactly the Boolean output of the existing one-key CTX source game `AdaptiveCtxDynamicKnownKeys.sourceGame true` of the per-slot client (in particular of the decision client `InitialPayloadLorSlotClient.decision`). The private flag adds no query and no reply (`InitialPayloadNonceSource.checked_program`).
- `bad` is the genuine unfiltered nonce-event mass: the probability that, in the unfiltered run of the per-slot client itself, some selected seal request reused a nonce already used on the selected key. It depends only on the bit, the target, the slot and the configuration, not on the public event or the event side; `bad_event` and `bad_decision` show that the flag mass of the unfiltered run of any slot-event client, and of the decision client, is this one value.
- `nonce_gap`: for every public event, the unfiltered and checked per-slot success probabilities are within `bad` of each other in both directions. For each challenger key this is the fundamental lemma of the two handlers on the complete adaptive client (`InitialPayloadNonceComparison.decision_gap`, with the observer returning the client's Boolean decision), and the per-key bounds average over the shared key draw. `nonce_gap_decision` states it at the target event with the loss written as the flag mass of the decision client, and `nonce_gap_source` with the checked game written as the CTX source game.

There is no cryptographic premise, no caller-supplied execution equality and no hypothesis at all: the remaining loss is the genuine unfiltered nonce-event probability, which later work packages bound. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (slotCore slotEvent decision)
open RegistrationNativePlatformPublicAdapterHybridArithmetic (Close close_of_absDiff average)
open AdaptiveCtxDynamicKnownKeys (Spec initialSource)

/-- For one challenger key, the unfiltered and checked runs of any Boolean client differ by at most the unfiltered flag mass. -/
private theorem key_gap (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : OracleComp Spec Bool) (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    Close (𝒟[Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
        work).run before] {true})
      (𝒟[Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key)
        work).run before] {true})
      (Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
        work).run before}[result.2.2 = true]) := by
  have gap := RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.decision_gap decode crypto key work before
    (fun result => pure result.1)
  simp only [bind_pure_comp, prEvent_eq_evalDist_singleton] at gap
  exact close_of_absDiff _ _ _ gap

/-- Two-sided pointwise closeness averages over one shared draw. -/
private theorem close_average {K : Type} (prior : ProbComp K) (left right : K → ProbComp Bool) (error : K → ℝ≥0∞)
    (pointwise : ∀ k, Close (𝒟[left k] {true}) (𝒟[right k] {true}) (error k)) :
    Close (𝒟[prior >>= left] {true}) (𝒟[prior >>= right] {true})
      (∑' k, Pr{let sampled ← prior}[sampled = k] * error k) :=
  ⟨average prior left right error fun k _ => (pointwise k).1,
    average prior right left error fun k _ => (pointwise k).2⟩

/-- After a uniform challenger key draw, the unfiltered and checked runs of any Boolean client differ by at most the unfiltered flag mass of the same draw. -/
private theorem drawn_gap (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (work : OracleComp Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    Close (𝒟[$ᵗ CtxRomAuth.CtxKey >>= fun key => Prod.fst <$> (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run before] {true})
      (𝒟[$ᵗ CtxRomAuth.CtxKey >>= fun key => Prod.fst <$> (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key) work).run before] {true})
      (Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run before)}[
          result.2.2 = true]) := by
  rw [prEvent_bind_eq_tsum]
  exact close_average _ _ _ _ fun key => key_gap decode crypto key work before

/-- The unfiltered flag mass does not see an output map of the client. -/
private theorem bad_map {X Y : Type} (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (f : X → Y) (work : OracleComp Spec X) (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
        (f <$> work)).run before}[result.2.2 = true] =
      Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
        work).run before}[result.2.2 = true] := by
  rw [simulateQ_map, StateT.run_map, prEvent_map]

/-- The same after the uniform challenger key draw. -/
private theorem drawn_bad_map {X Y : Type} (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (f : X → Y) (work : OracleComp Spec X) (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) (f <$> work)).run before)}[
          result.2.2 = true] =
      Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run before)}[
          result.2.2 = true] :=
  prEvent_bind_congr _ _ _ _ _ fun key => bad_map decode crypto key f work before

/-- Erasing the private flag of the checked run from the cleared initial source gives the ordinary checked source run. -/
private theorem checked_run {X : Type} (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : OracleComp Spec X) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key)
        work).run (initialSource, false) =
      Prod.fst <$> (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key) work).run initialSource := by
  calc
    _ = Prod.fst <$> (Prod.map id Prod.fst <$> (simulateQ
          (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key) work).run
          (initialSource, false)) := by
      rw [Functor.map_map]
      rfl
    _ = _ := congrArg (Prod.fst <$> ·)
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked_program decode crypto key work (initialSource, false))

section Client
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)

/-- The checked-nonce per-slot game for a public event `event`: the challenger samples the selected CTX key and runs the slot event client under the checked nonce handler (which refuses a repeated selected nonce and records the private flag) from the initial source with the flag cleared. -/
noncomputable def checked (event : PublicResult A → Bool) : ProbComp Bool := do
  let key ← $ᵗ CtxRomAuth.CtxKey
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
    (slotEvent event s <$> slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
    (initialSource, false)

/-- The genuine unfiltered nonce-event mass of the per-slot client: the probability that the private flag is set at the end of the unfiltered run of `slotCore` after a uniform challenger key draw, i.e. that some selected seal request reused a nonce already used on the selected key. It does not depend on any public event. -/
noncomputable def bad : ℝ≥0∞ :=
  Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
      (initialSource, false))}[result.2.2 = true]

/-- The checked per-slot game is the Boolean output of the ordinary one-key CTX source game of the slot event client. -/
theorem checked_source (event : PublicResult A → Bool) :
    checked setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s event =
      Prod.fst <$> AdaptiveCtxDynamicKnownKeys.sourceGame true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
        setup.source.crypto (slotEvent event s <$> slotCore setup checks wire route source ensureInit identityIndex serverKeyId view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary
          previous budget t s) := by
  unfold checked AdaptiveCtxDynamicKnownKeys.sourceGame
  rw [map_bind]
  exact bind_congr fun key => checked_run _ _ key _

/-- At the target event, the checked per-slot game is the Boolean output of the CTX source game of the decision client. -/
theorem checked_decision (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    checked setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) =
      Prod.fst <$> AdaptiveCtxDynamicKnownKeys.sourceGame true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
        setup.source.crypto (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
          guess w) :=
  checked_source setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s _

/-- The unfiltered flag mass of every slot event client is the event-free mass `bad`. -/
theorem bad_event (event : PublicResult A → Bool) :
    bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s =
      Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (slotEvent event s <$> slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure
          allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous
          budget t s)).run (initialSource, false))}[result.2.2 = true] :=
  (drawn_bad_map _ _ _ _ _).symm

/-- The unfiltered flag mass of the decision client, at every guess and event side, is the event-free mass `bad`. -/
theorem bad_decision (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s =
      Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
          guess w)).run (initialSource, false))}[result.2.2 = true] :=
  bad_event setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s _

/-- The nonce gap: for every public event, the unfiltered and checked per-slot success probabilities are within the genuine unfiltered nonce-event mass `bad` of each other, in both directions. -/
theorem nonce_gap (event : PublicResult A → Bool) :
    Close (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered setup checks wire route source
        ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper
        writer placeholder bounds bit adversary previous budget t s event] {true})
      (𝒟[checked setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
        event] {true})
      (bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s) := by
  rw [bad_event setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s event]
  exact drawn_gap _ _ _ _

/-- The nonce gap at the target event, with the loss written as the unfiltered flag mass of the decision client. -/
theorem nonce_gap_decision (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    Close (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered setup checks wire route source
        ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper
        writer placeholder bounds bit adversary previous budget t s
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)] {true})
      (𝒟[checked setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)] {true})
      (Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
          guess w)).run (initialSource, false))}[result.2.2 = true]) := by
  rw [← bad_decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w]
  exact nonce_gap setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s _

/-- The nonce gap at the target event against the Boolean output of the CTX source game of the decision client, the game of the following CTX hop. -/
theorem nonce_gap_source (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    Close (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered setup checks wire route source
        ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper
        writer placeholder bounds bit adversary previous budget t s
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)] {true})
      (𝒟[Prod.fst <$> AdaptiveCtxDynamicKnownKeys.sourceGame true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
        setup.source.crypto (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
          guess w)] {true})
      (bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s) := by
  rw [← checked_decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w]
  exact nonce_gap setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s _

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap_source
