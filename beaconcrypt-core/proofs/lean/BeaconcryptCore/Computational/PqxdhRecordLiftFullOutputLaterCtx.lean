-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftLaterCtx
import BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds
import BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputIdeal
import BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid

/-! The existing whole-client record hybrid consumes the concrete full-output validation bound. Worlds, selectors, aliases, and target counts retain their original definitions. -/
open OracleComp OracleSpec ENNReal CoreModels Aeneas
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhRecordLiftIdeal (View hops positions chainView ctxView)
open PqxdhRecordLiftLaterWorlds (Outcome RecordBounded chainsOf ctxRunOf)
open PqxdhRecordLiftLaterCtx (stepClientOf gameOf game_real_of game_replay_of)
open PqxdhRecordLiftFullOutputIdeal (integrityLoss)
open PqxdhRecordLiftCtxModeBounds (HashRoute TargetClass)
open PqxdhDeploymentInterface (Budget)
open PqxdhServerAuthExperiment (Setup Codec)
open AdaptiveCtxQueryBounds (SourceSeal)
open AdaptiveCtxReceive (IsRawQuery)
variable {n : Nat} {I KemSK Reader Response E X : Type} {baseSpec : OracleSpec I}
variable (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)

theorem hop_bound_of (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (budget : Budget)
    (client : OracleComp (WorldSpec n) (Outcome E X)) (records : RecordBounded budget client)
    (decision : View n E X → ProbComp Bool) (step : Fin (hops n budget)) (qHash qSeal qRaw : Nat)
    (hashBound : (stepClientOf setup codec route client decision budget step).IsQueryBoundP HashRoute qHash)
    (sealBound : (stepClientOf setup codec route client decision budget step).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : (stepClientOf setup codec route client decision budget step).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((gameOf setup codec route client decision budget step.val).boolDistance
      (gameOf setup codec route client decision budget (step.val + 1))) ≤
      integrityLoss (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto fallback
        (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
          (stepClientOf setup codec route client decision budget step)) qHash qRaw := by
  rw [PqxdhRecordLiftCtx.advantage_congr _ _ _ _ (game_real_of setup codec route budget client records decision step)
    (game_replay_of setup codec route budget client records decision step)]
  exact PqxdhRecordLiftFullOutputCtxBounds.selected_integrity _ _ fallback _ qHash qSeal qRaw
    hashBound sealBound rawBound small

theorem ctx_auth_loss_of (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (budget : Budget)
    (client : OracleComp (WorldSpec n) (Outcome E X)) (records : RecordBounded budget client)
    (decision : View n E X → ProbComp Bool) (qHash qRaw : Nat)
    (stepBounds : ∀ step : Fin (hops n budget), ∃ qSeal,
      (stepClientOf setup codec route client decision budget step).IsQueryBoundP HashRoute qHash ∧
      (stepClientOf setup codec route client decision budget step).IsQueryBoundP (TargetClass SourceSeal) qSeal ∧
      qSeal < 2 ^ 96 ∧
      (stepClientOf setup codec route client decision budget step).IsQueryBoundP (TargetClass IsRawQuery) qRaw) :
    ENNReal.ofReal
      ((chainsOf (fun _ => true) setup codec route client >>= fun result => decision (chainView result)).boolDistance
        (ctxRunOf (fun _ => .replay) id setup codec route client >>= fun result => decision (ctxView result))) ≤
      ∑ step : Fin (hops n budget), integrityLoss (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto
        fallback (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
          (stepClientOf setup codec route client decision budget step)) qHash qRaw := by
  have firstGame : (chainsOf (fun _ => true) setup codec route client >>= fun result => decision (chainView result)) =
      gameOf setup codec route client decision budget 0 := by
    rw [gameOf, PqxdhRecordLiftCtxHybrid.hybridModes_zero, PqxdhRecordLiftLaterCtx.allReal_decision_of]
  have lastGame : (ctxRunOf (fun _ => .replay) id setup codec route client >>= fun result => decision (ctxView result)) =
      gameOf setup codec route client decision budget (hops n budget) := by
    rw [gameOf, PqxdhRecordLiftLaterCtx.hybrid_last_of setup codec route budget client records]
  rw [firstGame, lastGame]
  apply PqxdhRecordLiftFullOutputHybrid.telescope (gameOf setup codec route client decision budget) (hops n budget)
  intro step
  obtain ⟨qSeal, hashBound, sealBound, small, rawBound⟩ := stepBounds step
  exact hop_bound_of setup codec route fallback budget client records decision step qHash qSeal qRaw
    hashBound sealBound rawBound small

end BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx.hop_bound_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx.hop_bound_of
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx.ctx_auth_loss_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx.ctx_auth_loss_of
