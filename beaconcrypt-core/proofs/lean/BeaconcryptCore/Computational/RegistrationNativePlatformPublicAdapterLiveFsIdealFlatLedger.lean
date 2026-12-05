-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient

/-! The fixed-draw record ledger keeps every original native callback, transcript update and client update. Its constant-bit draw still performs the original coin query. Passing the original draw recovers the complete original adversary handler, with the same full state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger
open PqxdhDeploymentSecrecy (Ledger TestState Admissible SameSession send uniformBytes)
open PqxdhDeploymentInterface (FreshBounds)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG scopeG readG)
variable {Reader Response : Type} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- Keep the actual coin and replace only the chosen bit. -/
def drawConst (bit : Bool) : OracleComp PqxdhDeploymentInterface.Spec Bool :=
  (fun _ : Fin 2 => bit) <$> PqxdhDeploymentSecrecy.coin 1

open Classical in
/-- The original ledger with its first-test draw made explicit. -/
noncomputable def ledgerImplWith (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : Std.U64)
    (bounds : FreshBounds) :
    QueryImpl PqxdhDeploymentInterface.FullSpec (StateT Ledger (OracleComp PqxdhDeploymentInterface.Spec))
  | .inl query => fun ledger =>
      (fun reply => (reply, ledger.record (.inl query) reply)) <$> (PqxdhDeploymentInterface.Spec.query query : OracleComp PqxdhDeploymentInterface.Spec _)
  | .inr (.test handle left right) => fun ledger =>
      if Admissible left right then
        match ledger.test with
        | none => do
            let bit ← draw
            let reply ← send handle (if bit then right else left)
            pure (reply, { ledger.record (.inr (.test handle left right)) reply with test := some ⟨bit, handle, 1⟩ })
        | some session =>
            if SameSession crypto codec serverKid ledger.transcript session.first handle then do
              let reply ← send handle (if session.bit then right else left)
              pure (reply, { ledger.record (.inr (.test handle left right)) reply with
                test := some { session with count := session.count + 1 } })
            else pure (none, ledger.record (.inr (.test handle left right)) none)
      else pure (none, ledger.record (.inr (.test handle left right)) none)
  | .inr (.fresh handle length) => fun ledger =>
      if bounds.min ≤ length ∧ length ≤ bounds.max then do
        let message ← uniformBytes length
        let reply ← send handle message
        pure (reply, { ledger.record (.inr (.fresh handle length)) reply with
          fresh := ledger.fresh ++ [⟨handle, message, reply⟩] })
      else pure (none, ledger.record (.inr (.fresh handle length)) none)


/-- The same native ledger wrapper, retaining the native transcript. -/
noncomputable def handlerWith (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : FreshBounds) :
    QueryImpl RegistrationNativeInterface.FullSpec
      (StateT RegistrationNativeLedger.State (OracleComp RegistrationNativeInterface.Spec))
  | .inl core => fun state =>
      (fun reply => (reply, RegistrationNativeLedger.record state ⟨.inl core, reply⟩)) <$>
        (RegistrationNativeInterface.Spec.query core : OracleComp RegistrationNativeInterface.Spec _)
  | .inr secrecy => fun state =>
      (fun result => (result.1, RegistrationNativeLedger.State.mk result.2
        (state.transcript ++ [⟨.inr secrecy, result.1⟩]))) <$>
        simulateQ RegistrationNativeLedger.legacyLift
          ((ledgerImplWith draw crypto codec serverKid bounds (.inr secrecy)).run state.ledger)

/-- The same public observation mode and original low compiler. -/
noncomputable def originalHandlerWith (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode)
      (StateT RegistrationNativeLedger.State (OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec)) :=
  (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
    (handlerWith draw crypto codec serverKid bounds)) ∘ₛ
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper mode

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The same view/low callbacks and reached client-state rejoin. -/
noncomputable def ledgerLowGWith {Root ObsT : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option Root)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) :
    StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
      ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query) :=
  fun before => do
    let result ← ((QueryImpl.mapStateTBase (lowG lastOf (scopeG query before))
      (originalHandlerWith draw crypto codecP serverKid bounds .P) query).run before.ledger).run before
    pure (result.1.1, { result.2 with ledger := result.1.2 })

/-- The complete adversary handler, with the original live-read branch. -/
noncomputable def ledgerGWith {Root ObsT : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option Root)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : FreshBounds) (refused : Option Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P)
      (StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK)))
  | .inl query => ledgerLowGWith draw lastOf crypto serverKid bounds query
  | .inr request => readG refused request

/-- Restoring the original draw recovers the original secrecy layer. -/
theorem ledgerImplWith_drawBit (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64) (bounds : FreshBounds) :
    ledgerImplWith PqxdhDeploymentSecrecy.drawBit crypto codec serverKid bounds =
      PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds := rfl

/-- Restoring the original draw recovers both complete native ledgers. -/
theorem handlerWith_drawBit (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64) (bounds : FreshBounds) :
    handlerWith PqxdhDeploymentSecrecy.drawBit crypto codec serverKid bounds =
      RegistrationNativeLedger.handler crypto codec serverKid bounds := rfl

/-- Restoring the original draw recovers the original mode compiler. -/
theorem originalHandlerWith_drawBit (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64) (bounds : FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) :
    originalHandlerWith PqxdhDeploymentSecrecy.drawBit crypto codec serverKid bounds mode =
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds mode := rfl

/-- Restoring the original draw recovers every public command callback. -/
theorem ledgerLowGWith_drawBit {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : FreshBounds) :
    ledgerLowGWith (source := source) (KemSK := KemSK) PqxdhDeploymentSecrecy.drawBit lastOf crypto serverKid bounds =
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerLowG lastOf crypto serverKid bounds := rfl

/-- Restoring the original draw recovers the entire original client handler. -/
theorem ledgerGWith_drawBit {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : FreshBounds) (refused : Option Nat) :
    ledgerGWith (source := source) (KemSK := KemSK) PqxdhDeploymentSecrecy.drawBit lastOf crypto serverKid bounds refused =
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith_drawBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith_drawBit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith_drawBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith_drawBit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith_drawBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith_drawBit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith_drawBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith_drawBit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith_drawBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith_drawBit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst includes [BeaconcryptCore.Computational.PqxdhDeploymentSecrecy.coin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith includes [BeaconcryptCore.Computational.PqxdhDeploymentSecrecy.send, BeaconcryptCore.Computational.PqxdhDeploymentSecrecy.uniformBytes]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, BeaconcryptCore.Computational.RegistrationNativeLedger.legacyLift]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith_drawBit excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith_drawBit includes [simulateQ, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith_drawBit includes [simulateQ, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith_drawBit includes [simulateQ, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith_drawBit includes [simulateQ, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith]
