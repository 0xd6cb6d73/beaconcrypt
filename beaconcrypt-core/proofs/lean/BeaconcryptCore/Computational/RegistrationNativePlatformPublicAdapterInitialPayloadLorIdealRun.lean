-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxRandom
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
/-! The random CTX endpoint of the initial-payload left-or-right bound as an ordinary probabilistic run, and the two views of the fairness step.

`R decode c core` is the random replay run of an adaptive dynamic known-key CTX client `core` with an arbitrary result type: the client is turned into the ordinary one-key client by the existing known-key reduction (`AdaptiveCtxDynamicKnownKeys.wrapped` from `initialReduction`), whose selected-key queries are answered by the random receive interpreter `PqxdhRecordLiftCtxRandom.randomReplayImpl` (uniform ciphertext bodies and tags of the plaintext length, replay-dictionary raw acceptance) from `AdaptiveCtxReceive.initialState`. `ideal_run` shows that the random view `AdaptiveCtxPrivacyGuard.randomView` of the Boolean decision client built from any observation `f` of `core` is exactly `f` applied to this run. It is an exact equality that follows from `PqxdhRecordLiftCtxRandom.randomView_eq` and the fact that interpretation commutes with mapping the result; no premise appears.

`guardSome s` keeps the public result of a per-slot client outcome only when the private slot tracker recorded slot `s`, and `guardNone t` keeps it only when the tracker recorded no slot and the result satisfies the frozen target event `frozenEvent t`: the eligibility event of the existing initial-payload experiment, outside the changed-prekey origin exception, at picked target `t`. `frozenEvent` is the event side `w = false` of `InitialPayloadLorPick.targetEvent` without its unused guess and bit arguments (`targetEvent_false`), and every per-target event implies it (`targetEvent_frozen`). The `any` lemmas express the slot event of `InitialPayloadLorSlotClient` and the no-slot component event of `InitialPayloadLorSlots` through these views (`guardSome_any`, `guardNone_any`). Finally `slot_run` and `decision_run` instantiate `ideal_run` for the per-slot client `InitialPayloadLorSlotClient.slotCore`: the CTX random endpoint of the per-slot decision client, which is the right-hand side of the CTX hop `InitialPayloadLorSlotCtx.ctx_hop`, is the `guardSome s` view of the random run of `slotCore`, observed through the event. All statements are exact equalities on the actual source definitions, with no cryptographic premise, no loss term and no caller-supplied execution equality. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot targetEvent broadEvent pick)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)

section Run

/-- The random replay run of an adaptive dynamic known-key CTX client: the known-key reduction from its initial state, interpreted by the random receive interpreter from the initial receive state. -/
noncomputable def R (decode : AdaptiveCtxReceive.RawDecoder) (c : Pqxdh.Crypto) {X : Type}
    (core : OracleComp AdaptiveCtxDynamicKnownKeys.Spec X) : ProbComp X :=
  Prod.fst <$> (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)
    (Prod.fst <$> AdaptiveCtxDynamicKnownKeys.wrapped c core AdaptiveCtxDynamicKnownKeys.initialReduction)).run
    AdaptiveCtxReceive.initialState

/-- The known-key reduction commutes with observing the client result. -/
private theorem wrapped_map (c : Pqxdh.Crypto) {X Y : Type} (f : X → Y)
    (core : OracleComp AdaptiveCtxDynamicKnownKeys.Spec X) (state : AdaptiveCtxDynamicKnownKeys.ReductionState) :
    Prod.fst <$> AdaptiveCtxDynamicKnownKeys.wrapped c (f <$> core) state =
      f <$> (Prod.fst <$> AdaptiveCtxDynamicKnownKeys.wrapped c core state) := by
  simp only [AdaptiveCtxDynamicKnownKeys.wrapped, simulateQ_map, StateT.run_map, Functor.map_map]

/-- **The random CTX endpoint is a run.** The random view of the decision client built from an observation `f` of an adaptive dynamic known-key client equals `f` applied to the random replay run `R` of that client. -/
theorem ideal_run (decode : AdaptiveCtxReceive.RawDecoder) (c : Pqxdh.Crypto) {X : Type} (f : X → Bool)
    (core : OracleComp AdaptiveCtxDynamicKnownKeys.Spec X) :
    AdaptiveCtxPrivacyGuard.randomView decode (AdaptiveCtxDynamicKnownKeys.decisionClient c (f <$> core)) =
      f <$> R decode c core := by
  rw [PqxdhRecordLiftCtxRandom.randomView_eq, AdaptiveCtxDynamicKnownKeys.decisionClient, wrapped_map, R,
    simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]

end Run

section Guards
variable {A : Type}

/-- The slot view: the public result of a successful outcome whose slot tracker recorded slot `s`, and `none` otherwise (including a failed startup). -/
def guardSome {Y : Type} {n : Nat} (s : PqxdhRecordLiftInterface.Slot n) (o : Option (Y × Tracker n)) : Option Y :=
  o.bind fun value => if value.2.selected = some s then some value.1 else none

/-- The frozen target event: the eligibility event of the initial-payload experiment, outside the changed-prekey origin exception, at picked target `t`. -/
noncomputable def frozenEvent (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (t : Target budget) (result : PublicResult A) : Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto
      (RegistrationNativeWire.ledgerCodec wire) result &&
    !RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event crypto
      (RegistrationNativeWire.ledgerCodec wire) result.selected &&
    decide (result.selected.bind (pick crypto wire budget) = some t)

/-- The no-slot view: the public result of a successful outcome whose slot tracker recorded no slot and which satisfies the frozen target event at `t`, and `none` otherwise. -/
noncomputable def guardNone {n : Nat} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (t : Target budget) (o : Option (PublicResult A × Tracker n)) : Option (PublicResult A) :=
  o.bind fun value =>
    if frozenEvent crypto wire budget t value.1 = true ∧ value.2.selected = none then some value.1 else none

/-- The eligibility side of the per-target event is the frozen target event. -/
theorem targetEvent_false (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (bit : Bool)
    (result : PublicResult A) :
    targetEvent crypto wire guess budget t false bit result = frozenEvent crypto wire budget t result := by
  simp only [targetEvent, broadEvent, Bool.false_eq_true, ↓reduceIte, frozenEvent]

/-- Every per-target event implies the frozen target event. -/
theorem targetEvent_frozen (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (result : PublicResult A) (event : targetEvent crypto wire guess budget t w bit result = true) :
    frozenEvent crypto wire budget t result = true := by
  have parts := (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_eq_true crypto wire guess
    budget t w bit result).mp event
  have eligible := RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent_eligibility crypto
    (RegistrationNativeWire.ledgerCodec wire) guess w bit result parts.1
  simp only [frozenEvent, eligible, parts.2.1, parts.2.2, Bool.not_false, decide_true, Bool.and_self]

/-- The slot event of an outcome is the event of its slot view. -/
theorem guardSome_any {Y : Type} {n : Nat} (s : PqxdhRecordLiftInterface.Slot n) (event : Y → Bool)
    (o : Option (Y × Tracker n)) :
    (guardSome s o).any event = o.any fun value => event value.1 && decide (value.2.selected = some s) := by
  rcases o with _ | ⟨value, tracker⟩
  · rfl
  · by_cases selected : tracker.selected = some s
    · simp [guardSome, selected]
    · simp [guardSome, selected]

/-- The no-slot component event of an outcome at any per-target event of target `t` is the event of its no-slot view. -/
theorem guardNone_any {n : Nat} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (o : Option (PublicResult A × Tracker n)) :
    (guardNone crypto wire budget t o).any (targetEvent crypto wire guess budget t w bit) =
      o.any fun value => targetEvent crypto wire guess budget t w bit value.1 && decide (value.2.selected = none) := by
  rcases o with _ | ⟨value, tracker⟩
  · rfl
  · by_cases selected : tracker.selected = none
    · by_cases frozen : frozenEvent crypto wire budget t value = true
      · simp [guardNone, selected, frozen]
      · have off : targetEvent crypto wire guess budget t w bit value = false := by
          cases hit : targetEvent crypto wire guess budget t w bit value
          · rfl
          · exact absurd (targetEvent_frozen crypto wire guess budget t w bit value hit) frozen
        simp [guardNone, selected, frozen, off]
    · simp [guardNone, selected]

end Guards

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

/-- The CTX random endpoint of the per-slot slot-event client for any public event is the slot view of the random run of the per-slot client, observed through the event. -/
theorem slot_run (event : PublicResult A → Bool) :
    AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
      (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotEvent event s <$>
          RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore setup checks wire route source
            ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
            erased helper writer placeholder bounds bit adversary previous budget t s)) =
      (fun o => (guardSome s o).any event) <$>
        R RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore setup checks wire route source
            ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
            erased helper writer placeholder bounds bit adversary previous budget t s) := by
  rw [ideal_run]
  congr 1
  funext o
  exact (guardSome_any s event o).symm

/-- The CTX random endpoint of the per-slot decision client (the right-hand side of the CTX hop) is the slot view of the random run of the per-slot client, observed through the per-target event. -/
theorem decision_run (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
      (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision setup checks wire route source
          ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer placeholder bounds bit adversary previous budget t s guess w)) =
      (fun o => (guardSome s o).any (targetEvent setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)) <$>
        R RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore setup checks wire route source
            ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
            erased helper writer placeholder bounds bit adversary previous budget t s) :=
  slot_run setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s _

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.ideal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.ideal_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardSome' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardSome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.frozenEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.frozenEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardSome_any' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardSome_any

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone_any

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.slot_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.slot_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.decision_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.decision_run
