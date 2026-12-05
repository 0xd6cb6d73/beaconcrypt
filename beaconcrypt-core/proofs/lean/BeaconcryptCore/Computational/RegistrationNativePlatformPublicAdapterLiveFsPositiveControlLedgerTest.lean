-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRegisteredWarmup
/-! The original first admitted Test keeps its actual bit, send, ledger and complete client callback states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- The original native ledger update for the first admitted Test records the actual reply even when it is absent. -/
noncomputable def firstTestLedger (handle : PqxdhDeploymentInterface.Handle)
    (left right : Pqxdh.Bytes) (bit : Bool) (reply : Option RawCtxSourceSend.Encrypted)
    (before : RegistrationNativeLedger.State) : RegistrationNativeLedger.State :=
  let recorded := RegistrationNativeLedger.record before ⟨.inr (.test handle left right), reply⟩
  { recorded with ledger := { recorded.ledger with test := some ⟨bit, handle, 1⟩ } }

/-- This is the actual private lowered send selected by the original ledger from a public Slice. -/
noncomputable def testSendLow (handle : PqxdhDeploymentInterface.Handle) (plaintext : Slice U8) :
    OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec (Option RawCtxSourceSend.Encrypted) :=
  match handle with
  | .peer keyId => RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.serverSend keyId plaintext))
  | .owner index => RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.beaconSend index plaintext))

/-- At the native ledger boundary ONE original bit draw and ONE original send retain the complete actual ledger and reply. -/
theorem first_test_native_run {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : PqxdhDeploymentInterface.Handle)
    (left right : Pqxdh.Bytes) (before : RegistrationNativeLedger.State)
    (admitted : PqxdhDeploymentSecrecy.Admissible left right) (untested : before.ledger.test = none) :
    (RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr (.test handle left right))).run before =
      (do
        let bit ← simulateQ RegistrationNativeLedger.legacyLift PqxdhDeploymentSecrecy.drawBit
        let reply ← simulateQ RegistrationNativeLedger.legacyLift
          (PqxdhDeploymentSecrecy.send handle (if bit then right else left))
        pure (reply, firstTestLedger handle left right bit reply before)) := by
  simp only [RegistrationNativeLedger.handler, PqxdhDeploymentSecrecy.ledgerImpl,
    StateT.run, admitted, ↓reduceIte, untested, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rfl

private theorem lowered_legacy_send (handle : PqxdhDeploymentInterface.Handle) (plaintext : Slice U8) :
    simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (simulateQ RegistrationNativeLedger.legacyLift
        (PqxdhDeploymentSecrecy.send handle (TranscriptAuthParts.absSlice plaintext))) = testSendLow handle plaintext := by
  cases handle with
  | peer keyId => exact RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr (.serverSend keyId plaintext))
  | owner index => exact RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr (.beaconSend index plaintext))

private theorem lowered_legacy_bit :
    simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (simulateQ RegistrationNativeLedger.legacyLift PqxdhDeploymentSecrecy.drawBit) =
      (fun value : Fin 2 => decide (value = (1 : Fin 2))) <$>
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inl 1) := by
  simp only [PqxdhDeploymentSecrecy.drawBit, PqxdhDeploymentSecrecy.coin,
    simulateQ_map, simulateQ_spec_query]
  rfl

private theorem upper_test (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P (.inr (.test handle left right)) =
      (RegistrationNativeInterface.FullSpec.query
        (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))) :
        OracleComp RegistrationNativeInterface.FullSpec (Option RawCtxSourceSend.Encrypted)) := by
  change simulateQ RegistrationNativeInterface.observeFull
    ((RegistrationNativeInterface.FullSuccessSpec.query
      (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)))) :
      OracleComp RegistrationNativeInterface.FullSuccessSpec (Option RawCtxSourceSend.Encrypted)) = _
  rw [simulateQ_spec_query]
  rfl

/-- At the public lowered boundary the admitted Test executes the original ONE coin and selected send with no reinitialization or discarded ledger field. -/
theorem first_test_low_run (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : PqxdhDeploymentInterface.Handle)
    (left right : Slice U8) (before : RegistrationNativeLedger.State)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (untested : before.ledger.test = none) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
      (RegistrationNativeWire.ledgerCodec
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds .P (.inr (.test handle left right))).run before =
      (do
        let value ← RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inl 1)
        let bit := decide (value = (1 : Fin 2))
        let reply ← testSendLow handle (if bit then right else left)
        pure (reply, firstTestLedger handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) bit reply before)) := by
  change ((simulateQ
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
      (RegistrationNativeLedger.handler crypto
        (RegistrationNativeWire.ledgerCodec
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper .P (.inr (.test handle left right)) :
      OracleComp RegistrationNativeInterface.FullSpec (Option RawCtxSourceSend.Encrypted))).run before) = _
  rw [upper_test]
  change ((simulateQ
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
      (RegistrationNativeLedger.handler crypto
        (RegistrationNativeWire.ledgerCodec
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds))
    ((RegistrationNativeInterface.FullSpec.query
      (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)))) :
      OracleComp RegistrationNativeInterface.FullSpec (Option RawCtxSourceSend.Encrypted))).run before) = _
  rw [simulateQ_spec_query]
  change simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    ((RegistrationNativeLedger.handler crypto _ serverKid bounds
      (.inr (.test handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)))).run before) = _
  rw [first_test_native_run crypto _ serverKid bounds handle _ _ before admitted untested]
  simp only [simulateQ_bind, simulateQ_pure]
  rw [lowered_legacy_bit]
  simp only [bind_map_left]
  congr 1
  funext value
  cases decide (value = (1 : Fin 2)) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, lowered_legacy_send] <;> rfl

/-- All first-Test ledger fields are the actual recorded fields; admission count one is independent of send success. -/
theorem first_test_ledger_fields (handle : PqxdhDeploymentInterface.Handle)
    (left right : Pqxdh.Bytes) (bit : Bool) (reply : Option RawCtxSourceSend.Encrypted)
    (before : RegistrationNativeLedger.State) :
    (firstTestLedger handle left right bit reply before).ledger.test = some ⟨bit, handle, 1⟩ ∧
    (firstTestLedger handle left right bit reply before).ledger.fresh = before.ledger.fresh ∧
    (firstTestLedger handle left right bit reply before).transcript =
      before.transcript ++ [⟨.inr (.test handle left right), reply⟩] ∧
    (firstTestLedger handle left right bit reply before).ledger.transcript =
      before.ledger.transcript ++ [⟨.inr (.test handle left right), reply⟩] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The actual generic client runs both first-Test low callbacks at their SAME complete reached states, then publishes the original returned ledger. -/
theorem first_test_client_run {Root ObsT : Type} {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : PqxdhDeploymentInterface.Handle)
    (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Root source KemSK)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (untested : before.ledger.ledger.test = none) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerLowG lastOf crypto serverKid bounds
      (.inr (.test handle left right))).run before =
      (do
        let chosen ← (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) before)
          (.inl (.inl 1))).run before
        let bit := decide (chosen.1 = (1 : Fin 2))
        let sent ← ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG lastOf
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) before))
          (testSendLow handle (if bit then right else left))).run chosen.2)
        pure (sent.1, { sent.2 with ledger := (firstTestLedger handle
          (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) bit sent.1 before.ledger) })) := by
  let low := RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG (source := source) (KemSK := KemSK) lastOf
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) before)
  let ledgerWork : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) :=
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
      (RegistrationNativeWire.ledgerCodec
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds .P (.inr (.test handle left right))).run before.ledger
  have normalized : ledgerWork = (do
      let value ← RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inl 1)
      let bit := decide (value = (1 : Fin 2))
      let reply ← testSendLow handle (if bit then right else left)
      pure (reply, firstTestLedger handle (TranscriptAuthParts.absSlice left)
        (TranscriptAuthParts.absSlice right) bit reply before.ledger)) :=
    first_test_low_run crypto serverKid bounds handle left right before.ledger admitted untested
  change (do
    let result ← (simulateQ low ledgerWork).run before
    pure (result.1.1, { result.2 with ledger := result.1.2 })) = _
  rw [normalized]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query, bind_assoc, pure_bind]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.firstTestLedger' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.firstTestLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.testSendLow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.testSendLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_native_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_low_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_ledger_fields' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_ledger_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_client_run
