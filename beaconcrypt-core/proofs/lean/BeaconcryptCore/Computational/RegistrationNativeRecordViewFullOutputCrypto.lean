-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeRecordViewCrypto
import BeaconcryptCore.Computational.CborRawRecordLiftFullOutputCrypto

/-! The same annotated native client and observations consume the full-output integrity loss. Existing chain, privacy, origin-map and source projections retain their definitions. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativeRecordViewFullOutputCrypto
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftIdeal (hops chainView ctxView)
open PqxdhRecordLiftLaterWorlds (chainsOf ctxRunOf RecordBounded)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open RegistrationNativeRecordPackage (Extra client ctx View)
open RegistrationNativeRecordViewCrypto (decision decision_coins)
variable {n : Nat} {I KemSK Reader Response E Value : Type} {baseSpec : OracleSpec I}
variable (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome E Value))
    (budget : PqxdhDeploymentInterface.Budget) (observe : View n E Value → Bool)

noncomputable def authLoss (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (qHash qRaw : Nat) : ℝ≥0∞ :=
  CborRawRecordLiftFullOutputCrypto.authLoss setup codec route (client work) budget
    (RegistrationNativeRecordViewCrypto.decision observe) fallback qHash qRaw

theorem random_bound (records : RecordBounded budget (client work)) (bill : BudgetKind → Nat)
    (billed : ∀ kind, Weighted (categoryCost kind)
      (PqxdhRecordLiftProtocol.schedule codec.frameRead route (client work) PqxdhRecordLiftProtocol.initialControl) (bill kind))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source hmac)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    ENNReal.ofReal ((observe <$> RegistrationNativeRecordViewCrypto.real setup codec route work).boolDistance
      (observe <$> ctx (fun _ => .random) setup codec route work)) ≤
      RegistrationNativeRecordViewCrypto.chainLoss setup codec route work budget observe hmac +
        authLoss setup codec route work budget observe fallback (bill .hash) (bill .raw) +
          RegistrationNativeRecordViewCrypto.privacyLoss setup codec route work budget observe := by
  have chain := PqxdhRecordLiftLaterChain.chain_loss_of setup codec route budget (client work) records hmac correct
    (fun old _ => RegistrationNativeRecordViewCrypto.decision observe old)
  have stepBills := fun step : Fin (hops n budget) => PqxdhRecordLiftLaterCtx.step_bills_of setup codec route
    (client work) bill billed (decision observe) 0 (decision_coins observe) budget step
  have auth := CborRawRecordLiftFullOutputCrypto.auth_bound_of setup codec route (client work) budget
    (decision observe) fallback (bill .hash) (bill .raw) records
    (fun step => ⟨1, (stepBills step).2.1, (stepBills step).2.2.1, by norm_num, (stepBills step).2.2.2⟩)
  have privacy := PqxdhRecordLiftLaterPriv.ctx_priv_loss_of setup codec route budget (client work) records (decision observe)
  have first := PqxdhRecordLiftFullOutputHybrid.ofReal_triangle
    (chainsOf (fun _ => false) setup codec route (client work) >>= fun result => decision observe (chainView result))
    (chainsOf (fun _ => true) setup codec route (client work) >>= fun result => decision observe (chainView result))
    (ctxRunOf (fun _ => .replay) id setup codec route (client work) >>= fun result => decision observe (ctxView result))
  have last := PqxdhRecordLiftFullOutputHybrid.ofReal_triangle
    (chainsOf (fun _ => false) setup codec route (client work) >>= fun result => decision observe (chainView result))
    (ctxRunOf (fun _ => .replay) id setup codec route (client work) >>= fun result => decision observe (ctxView result))
    (ctxRunOf (fun _ => .random) id setup codec route (client work) >>= fun result => decision observe (ctxView result))
  have compared := last.trans (add_le_add (first.trans (add_le_add chain auth)) privacy)
  simpa only [RegistrationNativeRecordViewCrypto.real, RegistrationNativeRecordPackage.ctx,
    RegistrationNativeRecordViewCrypto.chainLoss, authLoss, RegistrationNativeRecordViewCrypto.privacyLoss,
    CborRawRecordLiftCrypto.chainLoss, CborRawRecordLiftCrypto.privacyLoss,
    Functor.map_map, decision, bind_pure_comp, Function.comp_def] using compared

end BeaconcryptCore.Computational.RegistrationNativeRecordViewFullOutputCrypto

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeRecordViewFullOutputCrypto.random_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeRecordViewFullOutputCrypto.random_bound
