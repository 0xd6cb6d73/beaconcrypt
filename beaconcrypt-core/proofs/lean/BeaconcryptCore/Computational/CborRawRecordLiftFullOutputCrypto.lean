-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.CborRawRecordLiftCrypto
import BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputLaterCtx

/-! Full-output integrity loss for the same concrete CBOR cursor client and record worlds. Chain and privacy losses retain their existing definitions. -/
open OracleComp OracleSpec ENNReal CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.CborRawRecordLiftFullOutputCrypto
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Environment WorldSpec EffectKind Frame)
open PqxdhDeploymentInterface (FreshBounds Mode ModeSpec Budget)
open PqxdhRecordLiftIdeal (View chainView ctxView hops)
open PqxdhRecordLiftLaterWorlds (Outcome chainsOf ctxRunOf)
open CborRawRecordLiftBounds (client)
variable {n : Nat} {I KemSK Reader Response E X : Type} {baseSpec : OracleSpec I}

noncomputable def authLoss (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) (Outcome E X))
    (budget : Budget) (decision : View n E X → ProbComp Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (qHash qRaw : Nat) : ℝ≥0∞ :=
  ∑ step : Fin (hops n budget), PqxdhRecordLiftFullOutputIdeal.integrityLoss
    (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto fallback
    (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
      (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step)) qHash qRaw

theorem auth_bound_of (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) (Outcome E X))
    (budget : Budget) (decision : View n E X → ProbComp Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (qHash qRaw : Nat)
    (records : PqxdhRecordLiftLaterWorlds.RecordBounded budget work)
    (stepBounds : ∀ step : Fin (hops n budget), ∃ qSeal,
      (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step).IsQueryBoundP
        PqxdhRecordLiftCtxModeBounds.HashRoute qHash ∧
      (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step).IsQueryBoundP
        (PqxdhRecordLiftCtxModeBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) qSeal ∧
      qSeal < 2 ^ 96 ∧
      (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step).IsQueryBoundP
        (PqxdhRecordLiftCtxModeBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) qRaw) :
    ENNReal.ofReal
      ((chainsOf (fun _ => true) setup codec route work >>= fun result => decision (chainView result)).boolDistance
        (ctxRunOf (fun _ => .replay) id setup codec route work >>= fun result => decision (ctxView result))) ≤
      authLoss setup codec route work budget decision fallback qHash qRaw :=
  PqxdhRecordLiftFullOutputLaterCtx.ctx_auth_loss_of setup codec route fallback budget work records decision
    qHash qRaw stepBounds

end BeaconcryptCore.Computational.CborRawRecordLiftFullOutputCrypto

/-- info: 'BeaconcryptCore.Computational.CborRawRecordLiftFullOutputCrypto.auth_bound_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CborRawRecordLiftFullOutputCrypto.auth_bound_of
