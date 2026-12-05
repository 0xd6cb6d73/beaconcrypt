-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Fairness of the ideal pieces of the initial-payload left-or-right proof.

The skeleton `LorSkeleton.lor_of_hops` needs two fairness facts, `fairSome` and `fairNone`. Each says that, summed over the challenge bit, the probability of the per-target winning event (eligible and the attacker's guess equals the bit) is exactly half the summed probability of the per-target eligibility event. The first is about the ideal per-slot CTX endpoints, the second about the no-slot component of the slot partition.

`ideal bit t event s` is the CTX random endpoint of the per-slot client for any public event: the random view of the decision client that observes `event` together with tracker slot `s` on `LorSlotClient.slotCore`. At the per-target events it is literally the right-hand side of `LorSlotCtx.ctx_hop` (`ideal_decision`, by `rfl`), and it is the slot view `LorIdealRun.guardSome s` of the random run `LorIdealRun.R` observed through the event (`ideal_view`, from `LorIdealRun.slot_run`).

The proofs combine three facts.
- The winning event of a view is its eligibility event together with the condition that a fixed function of the view, the attacker's guess on the kept public result, equals the bit (`guess_split`), and the eligibility event does not depend on the bit (`frozen_fun`).
- The views have the same law under both bits: `LorIdealCommon.ideal_common` for the slot view of the random run and `LorNoneCommon.none_common` for the no-slot view `LorIdealRun.guardNone` of the slot-partition run `LorSlots.run`.
- A fair bit is independent of a bit-free view, so the guess hits the bit with probability one half on the eligible part (`IdealFairness.projected_fair`), and the sum over the bit is twice the fair-bit average (`BitAverage.success`). This is `fair_sum`.

`fair_some` has no premise. `fair_none` takes the configuration resources `Conversion view` and `AeadLength` of the slot partition and the per-publication budget `Respects`, exactly the premises of `none_common`, at the concrete wire, route and packet writer of the final endpoint. There is no cryptographic, probability, success or execution premise and no loss term: both statements are exact equalities on the actual source executions. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot targetEvent)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun (R guardSome guardNone frozenEvent)

section Generic

/-- **Fair sum.** If a bit-indexed run has a bit-free law, then, summed over the bit, the probability that an eligibility event holds and a fixed guess function equals the bit is half the summed probability of the eligibility event. -/
theorem fair_sum {Y : Type} (run : Bool → ProbComp Y) (common : ProbComp Y)
    (same : ∀ bit, run bit =ᵈ common) (eligible guess : Y → Bool) :
    ∑ bit, 𝒟[(fun y => eligible y && decide (guess y = bit)) <$> run bit] {true} =
      2⁻¹ * ∑ bit, 𝒟[eligible <$> run bit] {true} := by
  have fair := RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair
    run id common (fun bit => by simpa only [id_map] using same bit) (fun y => eligible y = true) guess
  have left := RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success
    (fun bit => (fun y => eligible y && decide (guess y = bit)) <$> run bit)
  have right := RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success
    (fun bit => eligible <$> run bit)
  have leftPr : 𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled
      (fun bit => (fun y => eligible y && decide (guess y = bit)) <$> run bit)] {true} =
      Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (id result) = true ∧ guess (id result) = bit] := by
    rw [← prEvent_eq_evalDist_singleton]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled
    simp only [map_bind, Functor.map_map, id, Bool.and_eq_true, decide_eq_true_eq]
  have rightPr : 𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled
      (fun bit => eligible <$> run bit)] {true} =
      Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (id result) = true] := by
    rw [← prEvent_eq_evalDist_singleton]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled
    simp only [map_bind, Functor.map_map, id]
  rw [← leftPr, ← rightPr, left, right] at fair
  simp only [Fintype.sum_bool]
  have half : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  have finite : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
  rw [← mul_add, ← mul_add] at fair
  rw [add_comm (𝒟[(fun y => eligible y && decide (guess y = true)) <$> run true] {true}),
    add_comm (𝒟[eligible <$> run true] {true})]
  exact (ENNReal.mul_right_inj half finite).1 fair

end Generic

section Guards
variable {A : Type}

/-- The eligibility side of the per-target event does not depend on the bit: it is the frozen target event. -/
theorem frozen_fun (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (bit : Bool) :
    targetEvent crypto wire guess budget t false bit = frozenEvent crypto wire budget t :=
  funext (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_false crypto wire guess budget t bit)

/-- On a view, the winning side of the per-target event is the frozen target event together with the condition that the attacker's guess on the kept public result equals the bit. -/
theorem guess_split (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (bit : Bool)
    (y : Option (PublicResult A)) :
    y.any (targetEvent crypto wire guess budget t true bit) =
      (y.any (frozenEvent crypto wire budget t) &&
        decide (y.any (fun result => guess result.publication result.answer) = bit)) := by
  rcases y with _ | result
  · rfl
  · simp only [Option.any_some, targetEvent, RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent, frozenEvent,
      RegistrationNativePlatformPublicAdapterInitialPayloadEvents.guessingEvent,
      RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent, ↓reduceIte]
    cases decide (guess result.publication result.answer = bit) <;> simp

end Guards

section Some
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
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget)

local notation "SLOTCORE" => RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore setup checks wire route source
  ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  placeholder bounds

/-- The ideal per-slot endpoint for any public event: the CTX random view of the decision client that observes the event together with tracker slot `s` on the per-slot client. Its argument order is that of the skeleton field `Games.ideal`. -/
noncomputable def ideal (bit : Bool) (t : Target budget) (event : PublicResult A → Bool) (s : Slot budget) : ProbComp Bool :=
  AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
    (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotEvent event s <$>
        SLOTCORE bit adversary previous budget t s))

/-- At the per-target events, the ideal endpoint is literally the random endpoint of the CTX hop `LorSlotCtx.ctx_hop`. -/
theorem ideal_decision (bit : Bool) (t : Target budget) (s : Slot budget)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    ideal setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer placeholder bounds adversary previous budget bit t
        (targetEvent setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) s =
      AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
        (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision setup checks wire route source ensureInit
            identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            placeholder bounds bit adversary previous budget t s guess w)) :=
  rfl

/-- The ideal endpoint is the event of the slot view of the random run of the per-slot client. -/
theorem ideal_view (bit : Bool) (t : Target budget) (event : PublicResult A → Bool) (s : Slot budget) :
    ideal setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer placeholder bounds adversary previous budget bit t event s =
      (fun y => y.any event) <$> (guardSome s <$>
        R RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto
          (SLOTCORE bit adversary previous budget t s)) := by
  unfold ideal
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.slot_run, Functor.map_map]

/-- **Fairness of the ideal slot endpoints** (skeleton hypothesis `fairSome`). -/
theorem fair_some (guess : RegistrationNativeExperiment.Public → A → Bool) :
    ∀ (t : Target budget) (s : Slot budget),
      ∑ bit, 𝒟[ideal setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
          reservePeer reserveFrame erased helper writer placeholder bounds adversary previous budget bit t
          (targetEvent setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t true bit) s]
          {true} =
        2⁻¹ * ∑ bit, 𝒟[ideal setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds adversary previous budget bit t
          (targetEvent setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t false bit) s]
          {true} := by
  intro t s
  simp only [ideal_view, frozen_fun, guess_split]
  have key := fair_sum
    (fun bit => guardSome s <$> R RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto
      (SLOTCORE bit adversary previous budget t s))
    (guardSome s <$> R RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto
      (SLOTCORE false adversary previous budget t s))
    (fun bit => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.ideal_common setup checks wire route source
      ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder bounds adversary previous budget t s RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode bit)
    (fun y => y.any (frozenEvent setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) budget t))
    (fun y => y.any fun result => guess result.publication result.answer)
  exact key

end Some

section None
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget)

local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "packetWriter" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- The slot-partition component at tracker value `o` is the tracker-restricted event of the slot-partition run. -/
private theorem component_run (bit : Bool) (t : Target budget) (event : PublicResult A → Bool)
    (o : Option (Slot budget)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds bit
        adversary previous budget t event o =
      (fun outcome => outcome.any fun value => event value.1 && decide (value.2.selected = o)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run setup checks wire route source ensureInit identityIndex
          serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds
          bit adversary previous budget t := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run
  simp only [map_bind]

/-- The no-slot component at a per-target event is the event of the no-slot view of the slot-partition run. -/
theorem none_view (guess : RegistrationNativeExperiment.Public → A → Bool) (bit : Bool) (t : Target budget) (w b : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds bit
        adversary previous budget t (targetEvent setup.source.crypto canonical guess budget t w b) none =
      (fun y => y.any (targetEvent setup.source.crypto canonical guess budget t w b)) <$>
        (guardNone setup.source.crypto canonical budget t <$>
          RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run setup checks wire route source ensureInit identityIndex
            serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds
            bit adversary previous budget t) := by
  rw [component_run, Functor.map_map]
  congr 1
  funext o
  exact (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone_any setup.source.crypto canonical guess budget t
    w b o).symm

/-- **Fairness of the no-slot component** (skeleton hypothesis `fairNone`). -/
theorem fair_none (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (guess : RegistrationNativeExperiment.Public → A → Bool) :
    ∀ t : Target budget,
      ∑ bit, 𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component setup checks wire route source ensureInit
          identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter
          placeholder bounds bit adversary previous budget t (targetEvent setup.source.crypto canonical guess budget t true bit) none]
          {true} =
        2⁻¹ * ∑ bit, 𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component setup checks wire route source
          ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper
          packetWriter placeholder bounds bit adversary previous budget t (targetEvent setup.source.crypto canonical guess budget t false bit)
          none] {true} := by
  intro t
  simp only [none_view]
  simp only [frozen_fun, guess_split]
  have key := fair_sum
    (fun bit => guardNone setup.source.crypto canonical budget t <$>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds
        bit adversary previous budget t)
    (guardNone setup.source.crypto canonical budget t <$>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds
        false adversary previous budget t)
    (fun bit => RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.none_common setup checks source ensureInit
      identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      placeholder bounds adversary previous budget t converted length bounded bit)
    (fun y => y.any (frozenEvent setup.source.crypto canonical budget t))
    (fun y => y.any fun result => guess result.publication result.answer)
  exact key

end None

#guard_full_output_values fair_some includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommon.ideal_common,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.slot_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success, fair_sum, guess_split, frozen_fun]

#guard_full_output_values fair_none includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.none_common,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone_any, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success, fair_sum, guess_split, frozen_fun]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_sum

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.frozen_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.frozen_fun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.guess_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.guess_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.none_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.none_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_none
