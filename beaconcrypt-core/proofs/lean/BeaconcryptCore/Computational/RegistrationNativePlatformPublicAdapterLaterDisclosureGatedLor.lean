-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedLorInitial
import BeaconcryptCore.Computational.RegistrationNativeLorEntropy

/-! Exact left-or-right fairness for the post-extended gated run of the archival later-disclosure experiment, for an arbitrary environment and an arbitrary adaptive post continuation.

The first phase of the post-extended raw run `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterRun` is the literal first phase of `RegistrationNativePlatformGatedEntropyInitial.run`, so its test-bit swap coupling is the one of `RegistrationNativePlatformGatedLorInitial.world_couple` (`Swap.simulateQ_run` with `RegistrationNativePlatformGatedRecordLorCoupling.{Related, Escaped, escaped_keep, step_couple}`). The post phase is then appended to the two coupled first-phase results (`post_couple`): on the related branch the two first-phase values and complete native states are equal, so the same post execution runs on both sides and the two final views differ only in the flipped test bit of the retained ledger (`PqxdhRecordLiftLor.lorGuess_flip`); on the escaped branch an admitted test sits on a caller-known handle, the post phase keeps the first-phase ledger and every caller-known kernel (`post_escaped`, from `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_known`), so neither final view is hidden-test eligible (`PqxdhRecordLiftLor.lorGuess_escaped`). Averaging (`CborRawRecordEntropyAveraging.lor_half`) gives exact one-half fairness in the zeroed post-extended world (`lor_zeros`), and the post-extended hiding law `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later` moves both the winning and the eligibility event to the identity-replacement random-record world (`lor`). Finally `native_lor` restates `lor` for the native LR events `RegistrationNativeLorEntropy.{winning, eligible}` on the actual post-extended gated program run `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run`, through `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.run_transport` and the projection lemmas `RegistrationNativeLorEntropy.{project_winning, project_eligible}`, mirroring `RegistrationNativePlatformGatedNativeIdeal.lor`. No statement of this module has a premise. -/
open OracleComp OracleSpec ENNReal CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor
open PqxdhRecordLiftInterface (Environment)
open PqxdhRecordLiftIdeal (KeyMode CtxPrivate Client PublicHiding ctxView lorGuess lorEligible)
open PqxdhRecordLiftSwap (Swap SimRel)
open PqxdhDeploymentInterface (ModeSpec FreshBounds asModeO)
open PqxdhDeploymentSecrecy (Ledger)
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftWorldCompiler (Label)
open PqxdhRecordLiftFlat (zeros ledgerInv_empty)
open PqxdhRecordLiftLor (lorGuess_flip lorGuess_escaped lorGuess_hiding lorEligible_hiding)
open CborRawRecordFlat (NativeState)
open RegistrationNativePlatformGatedRecordFreshCoupling (fullImpl)
open RegistrationNativePlatformGatedRecordLorCoupling (Related Escaped escaped_keep step_couple)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat (postRun postRun_known laterRun)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec
local notation "Born" => PqxdhRegistrationJointServerBirth.ClientCreated (Std.Array Std.U8 151#usize)
variable {n : Nat} {ι KemSK Reader Response E X Out Failure Value : Type} {base : OracleSpec ι}

/-- An admitted test on a caller-known handle remains an escape after the post phase: the first-phase ledger is retained and every caller-known kernel persists through the post execution. -/
theorem post_escaped (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (serverKid : Std.U64) (adversary : OracleComp PostSpec Out) (ledger : Ledger) (state : NativeState n E)
    (escaped : Escaped setup.source.crypto codec serverKid (ledger, state)) (result : Out × NativeState n E)
    (reached : result ∈ support (postRun modes replace setup codec route adversary state)) :
    Escaped setup.source.crypto codec serverKid (ledger, result.2) := by
  obtain ⟨before, entry, after, handle, left, right, transcript, query, admitted, known⟩ := escaped
  exact ⟨before, entry, after, handle, left, right, transcript, query, admitted,
    postRun_known modes replace setup codec route adversary state handle known result reached⟩

/-- Appending the post phase to two coupled first-phase results keeps the test-bit swap: on the related branch the first-phase values and complete native states agree, so the same post execution runs on both sides and only the retained test bit is flipped; on the escaped branch neither final view is hidden-test eligible. -/
theorem post_couple (modes : Label n → KeyMode) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (serverKid : Std.U64)
    (continuation : X → E → OracleComp PostSpec Out) (decision eligible : PublicHiding n E (X × Out) → Bool)
    (created : Born) (firstResult secondResult : X × Ledger × NativeState n E)
    (related : SimRel Related (Escaped setup.source.crypto codec serverKid)
      (Escaped setup.source.crypto codec serverKid) firstResult secondResult) :
    Swap (fun r₁ r₂ => lorGuess setup.source.crypto codec serverKid decision eligible (ctxView r₁) =
        lorGuess setup.source.crypto codec serverKid (fun projection => !decision projection) eligible (ctxView r₂))
      ((fun later => ((some (created, ((firstResult.1, later.1), firstResult.2.1), later.2.1.1.1), later.2.1.2),
          later.2.2)) <$>
        postRun modes zeros setup codec route (continuation firstResult.1 firstResult.2.2.1.1.1) firstResult.2.2)
      ((fun later => ((some (created, ((secondResult.1, later.1), secondResult.2.1), later.2.1.1.1), later.2.1.2),
          later.2.2)) <$>
        postRun modes zeros setup codec route (continuation secondResult.1 secondResult.2.2.1.1.1) secondResult.2.2) := by
  rcases firstResult with ⟨x₁, ledger₁, state₁⟩
  rcases secondResult with ⟨x₂, ledger₂, state₂⟩
  rcases related with ⟨hx, hstate, hledger, _⟩ | ⟨escaped₁, escaped₂⟩
  · dsimp only at hx hstate hledger
    subst x₂ state₂ ledger₂
    refine (Swap.refl (postRun modes zeros setup codec route (continuation x₁ state₁.1.1.1) state₁)
      (R := Eq) fun _ => rfl).map ?_
    rintro later _ rfl
    exact (lorGuess_flip setup.source.crypto codec serverKid decision eligible (x₁, later.1) ledger₁ later.2.1.1.1
      _ _ _).symm
  · refine Swap.escape _ _ fun a ha b hb => ?_
    rw [support_map] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact (lorGuess_escaped setup.source.crypto codec serverKid decision eligible (x₁, a.1) ledger₁
      (CborRawRecordFlat.project a.2) _ _
      (post_escaped modes zeros setup codec route serverKid _ ledger₁ state₁ escaped₁ a ha)).trans
      (lorGuess_escaped setup.source.crypto codec serverKid _ eligible (x₂, b.1) ledger₂
        (CborRawRecordFlat.project b.2) _ _
        (post_escaped modes zeros setup codec route serverKid _ ledger₂ state₂ escaped₂ b hb)).symm

/-- The first-phase test-bit swap of the actual zeroed gated record world survives the complete post phase: the post-extended raw run is coupled with itself so that every public decision on the final view wins on one side exactly when its negation wins on the other. -/
theorem world_couple (modes : Label n → KeyMode) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (decision eligible : PublicHiding n E (X × Out) → Bool)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    Swap (fun r₁ r₂ => lorGuess setup.source.crypto codec serverKid decision eligible (ctxView r₁) =
        lorGuess setup.source.crypto codec serverKid (fun projection => !decision projection) eligible (ctxView r₂))
      (laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state)
      (laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state) := by
  unfold laterRun
  refine (Swap.simulateQ_run (fullImpl modes zeros setup codec route env reserve serverKid bounds)
    (fullImpl modes zeros setup codec route env reserve serverKid bounds) Related
    (Escaped setup.source.crypto codec serverKid) (Escaped setup.source.crypto codec serverKid)
    (escaped_keep modes zeros setup codec route env reserve serverKid bounds)
    (escaped_keep modes zeros setup codec route env reserve serverKid bounds)
    (step_couple modes setup codec route env reserve serverKid bounds) (asModeO .P adversary) _ _
    ⟨rfl, rfl, ledgerInv_empty⟩).bind ?_
  exact post_couple modes setup codec route serverKid continuation decision eligible
    (PqxdhRegistrationJointServerBirth.encode created)

/-- In the zeroed post-extended gated record world, a public decision on the final view (including the post output) wins on exactly half the eligible runs whose admitted test handles are hidden. -/
theorem lor_zeros (modes : Label n → KeyMode) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (decision eligible : PublicHiding n E (X × Out) → Bool)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    𝒟[(fun result => lorGuess setup.source.crypto codec serverKid decision eligible (ctxView result)) <$>
      laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state] {true} =
      2⁻¹ * 𝒟[(fun result => lorEligible setup.source.crypto codec serverKid eligible (ctxView result)) <$>
        laterRun modes zeros setup codec route env reserve serverKid bounds adversary continuation created state]
          {true} :=
  CborRawRecordEntropyAveraging.lor_half setup.source.crypto codec serverKid decision eligible _
    (world_couple modes setup codec route env reserve serverKid bounds adversary continuation decision eligible created
      state)

/-- The actual post-extended random-record gated world keeps arbitrary public eligibility on the final view unbiased with respect to its hidden test bit: the winning probability is exactly half the probability of hidden-test eligibility. -/
theorem lor (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (serverKid : Std.U64) (bounds : FreshBounds) (adversary : OracleComp (ModeSpec .P) X)
    (continuation : X → E → OracleComp PostSpec Out) (decision eligible : PublicHiding n E (X × Out) → Bool)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    𝒟[(fun result => lorGuess setup.source.crypto codec serverKid decision eligible (ctxView result)) <$>
      laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created
        state] {true} =
      2⁻¹ * 𝒟[(fun result => lorEligible setup.source.crypto codec serverKid eligible (ctxView result)) <$>
        laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created
          state] {true} := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later setup codec route env reserve
      serverKid bounds adversary continuation created state _
      (lorGuess_hiding setup.source.crypto codec serverKid decision eligible),
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later setup codec route env reserve
      serverKid bounds adversary continuation created state _
      (lorEligible_hiding setup.source.crypto codec serverKid eligible)]
  exact lor_zeros (fun _ => .random) setup codec route env reserve serverKid bounds adversary continuation decision
    eligible created state

/-- Exact native hidden-test fairness for the actual post-extended gated program run at any reached cache, cursor and private state: the native LR winning event (original test bit, final value including the post output) has exactly half the probability of native LR eligibility. -/
theorem native_lor (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKeyId : U64)
    (bounds : FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec .P) Value)
    (continuation : Value → E → OracleComp PostSpec Out)
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n) (secret : CtxPrivate n) :
    𝒟[RegistrationNativeLorEntropy.winning setup.source.crypto wire serverKeyId budget filter guess target <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run (fun _ => .random) id setup
        (RegistrationNativeWire.ledgerCodec wire) route env reserve serverKeyId bounds work continuation created initial
        shell control secret] {true} =
      2⁻¹ * 𝒟[RegistrationNativeLorEntropy.eligible setup.source.crypto wire serverKeyId budget filter target <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run (fun _ => .random) id setup
          (RegistrationNativeWire.ledgerCodec wire) route env reserve serverKeyId bounds work continuation created
          initial shell control secret] {true} := by
  rw [← RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.run_transport]
  simp only [Functor.map_map, RegistrationNativeLorEntropy.project_winning, RegistrationNativeLorEntropy.project_eligible]
  exact lor setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativeEntropyPort.environment env)
    (RegistrationNativePlatformGatedNativeEntropy.reserveLift reserve) serverKeyId bounds
    (RegistrationNativeEntropyCompile.compile .P work) (fun value state => continuation value state.2)
    (RegistrationNativeLorEntropy.analysisDecision guess)
    (RegistrationNativeLorEntropy.analysisEligible setup.source.crypto wire serverKeyId budget filter target)
    created (((([], initial), shell), control), secret)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.post_escaped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.post_escaped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.post_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.post_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.world_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.world_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.lor_zeros' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.lor_zeros

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.native_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedLor.native_lor
