-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedWeightedInitial
import BeaconcryptCore.Computational.RegistrationNativeWeightedFresh

/-! Selector-weighted fresh-message (APP) guessing for the post-extended gated run of the archival later-disclosure experiment, for an arbitrary environment and an arbitrary adaptive post continuation.

The first phase of the post-extended raw run `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterRun` is the literal first phase of `RegistrationNativePlatformGatedEntropyInitial.run`, so its byte-shift coupling is the one of `RegistrationNativePlatformGatedWeightedInitial.world_couple` (`Swap.simulateQ_run` with `RegistrationNativePlatformGatedRecordFreshCoupling.{FreshRelated, FreshEscaped, freshEscaped_keep, step_couple}`). The post phase is then appended to the two coupled first-phase results (`post_couple`): on the related branch the two first-phase values and complete native states are equal and the ledgers differ only by the byte shift of the chosen fresh message, so the same post execution runs on both sides and the masked hit of one side equals the masked shifted hit of the other (`CborRawRecordSelector.selected_shift`: the selector on the analysis projection cannot see the shift); on the escaped branch the chosen fresh message went to a caller-known handle, the post phase keeps the first-phase ledger and every caller-known kernel (`post_escaped`, from `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_known`), so neither side hits (`PqxdhRecordLiftFresh.{hitAt_escaped, shiftedHit_escaped}`). The selector-retaining byte-entropy averaging `CborRawRecordEntropyMass.fresh_bound` with `CborRawRecordWeightedFresh.mask_mass` gives the `256^{-min}` bound weighted by the selector's own mass in the zeroed post-extended world (`fresh_zeros`), the post-extended hiding law `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later` moves the winning event and the selector mass to the identity-replacement random-record world (`fresh_bytes`), and `native_fresh_bytes` restates it for the native APP events `RegistrationNativeWeightedFresh.{winning, selection}` on the actual post-extended gated program run `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run`, through `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.run_transport` and `RegistrationNativeWeightedFresh.{project_winning, project_selection}`, mirroring `RegistrationNativePlatformGatedNativeIdeal.fresh_bytes`. The final value of the post-extended run is the pair of the first-phase value and the post output, so the adaptive fresh claim and the selector may depend on the whole post execution. No statement of this module has a premise beyond the coupling relation that `world_couple` discharges itself. -/
open OracleComp OracleSpec ENNReal CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh
open PqxdhRecordLiftInterface (Environment)
open PqxdhRecordLiftIdeal (KeyMode CtxPrivate Client View PublicHiding ctxView publicHiding freshEvent handleSlot)
open PqxdhRecordLiftSwap (Swap SimRel)
open PqxdhDeploymentInterface (ModeSpec FreshBounds asModeO)
open PqxdhDeploymentSecrecy (Ledger)
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftWorldCompiler (Label)
open PqxdhRecordLiftFlat (zeros)
open PqxdhRecordLiftFresh (hitAt shiftedHit extend shiftLedger_empty freshEvent_hiding hitAt_escaped shiftedHit_escaped)
open CborRawRecordFlat (NativeState)
open CborRawRecordSelector (mask mask_hitAt mask_shiftedHit selected_shift)
open RegistrationNativePlatformGatedRecordFreshCoupling (fullImpl FreshRelated FreshEscaped freshEscaped_keep step_couple)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat (postRun postRun_known laterRun)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec
local notation "Born" => PqxdhRegistrationJointServerBirth.ClientCreated (Std.Array Std.U8 151#usize)
variable {n : Nat} {ι KemSK Reader Response E X Out Failure Value : Type} {base : OracleSpec ι}

/-- A chosen fresh message on a caller-known handle remains excluded after the post phase: the first-phase ledger is retained and every caller-known kernel persists through the post execution. -/
theorem post_escaped (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (adversary : OracleComp PostSpec Out) (index : Nat) (ledger : Ledger) (state : NativeState n E)
    (escaped : FreshEscaped index (ledger, state)) (result : Out × NativeState n E)
    (reached : result ∈ support (postRun modes replace setup codec route adversary state)) :
    FreshEscaped index (ledger, result.2) := by
  obtain ⟨entry, present, known⟩ := escaped
  exact ⟨entry, present, postRun_known modes replace setup codec route adversary state entry.handle known result reached⟩

/-- Appending the post phase to two byte-shift-coupled first-phase results keeps the masked byte shift: on the related branch the first-phase values and complete native states agree and only the chosen fresh message is shifted, so the same post execution runs on both sides; on the escaped branch neither final view hits. -/
theorem post_couple (modes : Label n → KeyMode) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (bounds : FreshBounds)
    (continuation : X → E → OracleComp PostSpec Out) (claim : X × Out → Option (Nat × Pqxdh.Bytes))
    (select : PublicHiding n E (X × Out) → Bool) (index length : Nat) (offsets : Fin length → Fin 256)
    (created : Born) (firstResult secondResult : X × Ledger × NativeState n E)
    (related : SimRel (FreshRelated bounds index (extend offsets)) (FreshEscaped index) (FreshEscaped index)
      firstResult secondResult) :
    Swap (fun r₁ r₂ => hitAt claim index length (ctxView (mask select r₁)) =
        shiftedHit bounds claim index length offsets (ctxView (mask select r₂)))
      ((fun later => ((some (created, ((firstResult.1, later.1), firstResult.2.1), later.2.1.1.1), later.2.1.2),
          later.2.2)) <$>
        postRun modes zeros setup codec route (continuation firstResult.1 firstResult.2.2.1.1.1) firstResult.2.2)
      ((fun later => ((some (created, ((secondResult.1, later.1), secondResult.2.1), later.2.1.1.1), later.2.1.2),
          later.2.2)) <$>
        postRun modes zeros setup codec route (continuation secondResult.1 secondResult.2.2.1.1.1) secondResult.2.2) := by
  rcases firstResult with ⟨x₁, ledger₁, state₁⟩
  rcases secondResult with ⟨x₂, ledger₂, state₂⟩
  rcases related with ⟨hx, hstate, hledger, long⟩ | ⟨escaped₁, escaped₂⟩
  · dsimp only at hx hstate hledger long
    subst x₂ state₂ ledger₂
    refine (Swap.refl (postRun modes zeros setup codec route (continuation x₁ state₁.1.1.1) state₁)
      (R := Eq) fun _ => rfl).map ?_
    rintro later _ rfl
    rw [mask_hitAt, mask_shiftedHit]
    exact selected_shift select bounds claim index length offsets (x₁, later.1) ledger₁ later.2.1.1.1
      later.2.2.base.produced (PqxdhRecordLiftProtocol.rawCounters later.2.1.2) (handleSlot later.2.1.2) long
  · refine Swap.escape _ _ fun a ha b hb => ?_
    rw [support_map] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    rw [mask_hitAt, mask_shiftedHit]
    change (select _ && hitAt claim index length
      (⟨some ((x₁, a.1), ledger₁, (CborRawRecordFlat.project a.2).1.1), a.2.2.base.produced,
        PqxdhRecordLiftProtocol.rawCounters a.2.1.2, handleSlot (CborRawRecordFlat.project a.2).1.2⟩ :
          View n E (X × Out))) =
      (select _ && shiftedHit bounds claim index length offsets
        (⟨some ((x₂, b.1), ledger₂, (CborRawRecordFlat.project b.2).1.1), b.2.2.base.produced,
          PqxdhRecordLiftProtocol.rawCounters b.2.1.2, handleSlot (CborRawRecordFlat.project b.2).1.2⟩ :
            View n E (X × Out)))
    rw [hitAt_escaped claim index length (x₁, a.1) ledger₁ (CborRawRecordFlat.project a.2) a.2.2.base.produced
        (PqxdhRecordLiftProtocol.rawCounters a.2.1.2)
        (post_escaped modes zeros setup codec route _ index ledger₁ state₁ escaped₁ a ha),
      shiftedHit_escaped bounds claim index length offsets (x₂, b.1) ledger₂ (CborRawRecordFlat.project b.2)
        b.2.2.base.produced (PqxdhRecordLiftProtocol.rawCounters b.2.1.2)
        (post_escaped modes zeros setup codec route _ index ledger₂ state₂ escaped₂ b hb)]
    simp only [Bool.and_false]

/-- The first-phase byte-shift coupling of the actual zeroed gated record world survives the complete post phase: for every fixed index, length and byte offsets the post-extended raw run is coupled with itself so that the masked hit on one side equals the masked shifted hit on the other; the claim and the selector read the final value including the post output. -/
theorem world_couple (modes : Label n → KeyMode) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (claim : X × Out → Option (Nat × Pqxdh.Bytes)) (select : PublicHiding n E (X × Out) → Bool)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E)
    (index length : Nat) (offsets : Fin length → Fin 256) :
    Swap (fun r₁ r₂ => hitAt claim index length (ctxView (mask select r₁)) =
        shiftedHit bounds claim index length offsets (ctxView (mask select r₂)))
      (laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state)
      (laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state) := by
  unfold laterRun
  refine (Swap.simulateQ_run (fullImpl modes zeros setup codec route env reserve serverKid bounds)
    (fullImpl modes zeros setup codec route env reserve serverKid bounds)
    (FreshRelated bounds index (extend offsets)) (FreshEscaped index) (FreshEscaped index)
    (freshEscaped_keep modes zeros setup codec route env reserve serverKid bounds index)
    (freshEscaped_keep modes zeros setup codec route env reserve serverKid bounds index)
    (step_couple modes setup codec route env reserve serverKid bounds index (extend offsets))
    (asModeO .P adversary) _ _
    ⟨rfl, (shiftLedger_empty index (extend offsets)).symm, fun _ member => absurd member List.not_mem_nil⟩).bind ?_
  exact post_couple modes setup codec route bounds continuation claim select index length offsets
    (PqxdhRegistrationJointServerBirth.encode created)

/-- In the zeroed post-extended gated record world, adaptive fresh-message guessing on the final view (including the post output), conjoined with an arbitrary public selector, has at most `256^{-min}` times the selector's own probability. -/
theorem fresh_zeros (modes : Label n → KeyMode) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (claim : X × Out → Option (Nat × Pqxdh.Bytes)) (select : PublicHiding n E (X × Out) → Bool)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    𝒟[(fun result => select (publicHiding (ctxView result)) && freshEvent claim (ctxView result)) <$>
      laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state] {true} ≤
      ((256 ^ bounds.min : Nat) : ℝ≥0∞)⁻¹ *
        𝒟[(fun result => select (publicHiding (ctxView result))) <$>
          laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state]
            {true} := by
  have entropy := CborRawRecordEntropyMass.fresh_bound bounds claim
    (mask select <$>
      laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state)
    (fun index length offsets =>
      (world_couple modes setup codec route env reserve serverKid bounds adversary continuation claim select created
        state index length offsets).map (fun _ _ related => related))
  simp only [Functor.map_map, CborRawRecordSelector.mask_fresh] at entropy
  exact entropy.trans (mul_le_mul' le_rfl
    (CborRawRecordWeightedFresh.mask_mass select
      (laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state)))

/-- The actual post-extended random-record gated world: adaptive fresh-message guessing on the final view, conjoined with an arbitrary public selector, has at most `256^{-min}` times the selector's own probability on the same complete execution. -/
theorem fresh_bytes (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (claim : X × Out → Option (Nat × Pqxdh.Bytes)) (select : PublicHiding n E (X × Out) → Bool)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    𝒟[(fun result => select (publicHiding (ctxView result)) && freshEvent claim (ctxView result)) <$>
      laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created
        state] {true} ≤
      ((256 ^ bounds.min : Nat) : ℝ≥0∞)⁻¹ *
        𝒟[(fun result => select (publicHiding (ctxView result))) <$>
          laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created
            state] {true} := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later setup codec route env reserve
      serverKid bounds adversary continuation created state
      (fun view => select (publicHiding view) && freshEvent claim view)
      (fun first second same => congrArg₂ (fun left right : Bool => left && right)
        (CborRawRecordWeightedFresh.selector_hiding select first second same)
        (freshEvent_hiding claim first second same)),
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later setup codec route env reserve
      serverKid bounds adversary continuation created state (fun view => select (publicHiding view))
      (CborRawRecordWeightedFresh.selector_hiding select)]
  exact fresh_zeros (fun _ => .random) setup codec route env reserve serverKid bounds adversary continuation claim
    select created state

/-- Exact selector-weighted native fresh guessing for the actual post-extended gated program run at any reached cache, cursor and private state: the native APP winning event (claim and selector on the final value including the post output) has at most `256^{-min}` times the probability of its own native selection. -/
theorem native_fresh_bytes (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKeyId : U64)
    (bounds : FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec .P) Value)
    (continuation : Value → E → OracleComp PostSpec Out)
    (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (target : RegistrationNativeCanonicalSelector.Target budget)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n) (secret : CtxPrivate n) :
    𝒟[RegistrationNativeWeightedFresh.winning setup.source.crypto wire serverKeyId budget claim target <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run (fun _ => .random) id setup
        (RegistrationNativeWire.ledgerCodec wire) route env reserve serverKeyId bounds work continuation created initial
        shell control secret] {true} ≤
      ((256 ^ bounds.min : Nat) : ℝ≥0∞)⁻¹ *
        𝒟[RegistrationNativeWeightedFresh.selection setup.source.crypto wire serverKeyId budget claim target <$>
          RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run (fun _ => .random) id setup
            (RegistrationNativeWire.ledgerCodec wire) route env reserve serverKeyId bounds work continuation created
            initial shell control secret] {true} := by
  rw [← RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.run_transport]
  simp only [Functor.map_map, RegistrationNativeWeightedFresh.project_winning,
    RegistrationNativeWeightedFresh.project_selection]
  exact fresh_bytes setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativeEntropyPort.environment env)
    (RegistrationNativePlatformGatedNativeEntropy.reserveLift reserve) serverKeyId bounds
    (RegistrationNativeEntropyCompile.compile .P work) (fun value state => continuation value state.2) claim
    (RegistrationNativeCanonicalSelector.analysisSelector setup.source.crypto wire serverKeyId budget claim target)
    created (((([], initial), shell), control), secret)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.post_escaped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.post_escaped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.post_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.post_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.world_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.world_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.fresh_zeros' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.fresh_zeros

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.fresh_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.fresh_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.native_fresh_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.native_fresh_bytes
