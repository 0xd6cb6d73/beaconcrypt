-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlTest
/-! The original first Test keeps its actual coin, scoped send, ledger and complete client/H states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
section GenericTest
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

omit [AdapterSealPrimitive.Operations] in
private theorem stack_program_run {iA iB : Type} {A : OracleSpec iA} {B : OracleSpec iB}
    {m : Type → Type} [Monad m] [LawfulMonad m] {S T Value : Type}
    (outer : QueryImpl A (StateT S (OracleComp B))) (inner : QueryImpl B (StateT T m))
    (work : OracleComp A Value) (state : S) (inside : T) :
    (simulateQ (stack outer inner) work).run (state, inside) =
      (fun actual => (actual.1.1, (actual.1.2, actual.2))) <$>
        (simulateQ inner ((simulateQ outer work).run state)).run inside := by
  symm
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run, Functor.map_map]
  exact id_map _

/-- This is the original ledgerG Test callback over the same full client/H interpreter. -/
noncomputable def testClientH (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) :
    StateT (StateG CellService.Handle source KemSK × StateH n source P KemSK) (OracleComp CellSpec)
      (Option RawCtxSourceSend.Encrypted) :=
  stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
    (wordH cfg rootIndex target) (.inl (.inr (.test handle left right)))

/-- The original first-Test coin and send run at their actual successive complete client/H states with one incoming scope. -/
theorem first_test_h_run (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (untested : client.ledger.ledger.test = none) :
    let scope := RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) client
    let low := stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG last scope) (wordH cfg rootIndex target)
    (testClientH cfg rootIndex target serverKid bounds refused handle left right).run (client, before) =
      (do
        let chosen ← (low (.inl (.inl 1))).run (client, before)
        let bit := decide (chosen.1 = (1 : Fin 2))
        let sent ← (simulateQ low (testSendLow handle (if bit then right else left))).run chosen.2
        pure (sent.1, ({ sent.2.1 with ledger := (firstTestLedger handle
          (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) bit sent.1 client.ledger) }, sent.2.2))) := by
  dsimp only
  unfold testClientH
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  change (fun actual => (actual.1.1, (actual.1.2, actual.2))) <$>
    ((simulateQ (wordH cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerLowG last cfg.setup.source.crypto serverKid bounds
        (.inr (.test handle left right))).run client)).run before) = _
  rw [first_test_client_run last cfg.setup.source.crypto serverKid bounds handle left right client admitted untested]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_bind, map_pure]
  simp only [stack_program_run, bind_map_left]
  rfl

end GenericTest
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- This is the actual original first-Test client result, including its real coin tick, scoped send and ledger publication. -/
noncomputable def testAfterH (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (value : Fin 2) (reply : Option RawCtxSourceSend.Encrypted)
    (before : StateH n source Unit Unit) (client : StateG CellService.Handle source Unit) :
    StateG CellService.Handle source Unit :=
  let handle := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction
  let left := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice
  let right := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice
  let scope := RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) client
  let chosen : StateG CellService.Handle source Unit :=
    ⟨client.ledger, client.roots, client.snapshots,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history, client.flag⟩
  let bit := decide (value = (1 : Fin 2))
  let sent := scopedSenderAfterH scope direction (if bit then right else left) reply (coinAfterH before) chosen
  { sent with ledger := (firstTestLedger handle (TranscriptAuthParts.absSlice left)
      (TranscriptAuthParts.absSlice right) bit reply client.ledger) }

/-- Every actual original Test bit supports its real scoped send and depth-three full state, with no caller coin/send support promise. -/
theorem control_first_test_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (value : Fin 2)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (started : SenderAt direction 2 before) (untested : client.ledger.ledger.test = none) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual : Option RawCtxSourceSend.Encrypted × StateH n source Unit Unit,
      (actual.1, (testAfterH direction value actual.1 before client, actual.2)) ∈ support (simulateQ cells
        ((testClientH cfg rootIndex target serverKid bounds refused
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction)
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice).run (client, before))) ∧
      actual.1 ≠ none ∧ SenderAt direction 3 actual.2 ∧
      actual.2.1.1.beacons = before.1.1.beacons ∧ frontendImage actual.2 = frontendImage before ∧
      actual.2.1.1.roots = before.1.1.roots ∧ actual.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
      actual.2.1.2 = before.1.2 ∧ actual.2.2 = before.2 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source world stop + CellService.coins
  let handle := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction
  let left := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice
  let right := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice
  let scope := RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG (.inr (.test handle left right)) client
  let chosen : StateG CellService.Handle source Unit :=
    ⟨client.ledger, client.roots, client.snapshots,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history, client.flag⟩
  let bit := decide (value = (1 : Fin 2))
  let plaintext := if bit then right else left
  have bytes : TranscriptAuthParts.absSlice plaintext =
      (if bit then RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRight
        else RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeft) := by
    dsimp only [plaintext]
    cases bit <;> rfl
  obtain ⟨nonempty, small⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_message_shape bit
  rw [← bytes] at nonempty small
  have advanced := (coin_after_sender_at direction 2 before).mpr started
  obtain ⟨actual, sent, nonnull, next, beacons, front, roots, parsed, provider, cache⟩ :=
    control_scoped_send_step initial prepared world stop rootIndex target serverKid bounds refused
      scope direction 2 (by decide) plaintext chosen (coinAfterH before) advanced nonempty small
  obtain ⟨coinBeacons, coinStore, coinOwners, coinRoots, coinParsed, coinProvider, coinCache, coinFront⟩ :=
    coin_after_fields before
  refine ⟨actual, ?_, nonnull, next, beacons.trans coinBeacons, front.trans coinFront,
    roots.trans coinRoots, parsed.trans coinParsed, provider.trans coinProvider, cache.trans coinCache⟩
  have admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_messages_admissible
  rw [first_test_h_run cfg rootIndex target serverKid bounds refused handle left right client before admitted untested]
  simp only [simulateQ_bind, simulateQ_pure]
  rw [mem_support_bind_iff]
  refine ⟨(value, (chosen, coinAfterH before)),
    client_coin_h_supported cfg world stop rootIndex target scope 1 value client before, ?_⟩
  rw [mem_support_bind_iff]
  refine ⟨(actual.1, (scopedSenderAfterH scope direction plaintext actual.1 (coinAfterH before) chosen, actual.2)), ?_, ?_⟩
  · let low := stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG last scope)
      (wordH cfg rootIndex target)
    have normalize : (simulateQ low (testSendLow handle plaintext)).run (chosen, coinAfterH before) =
        (scopedSenderH cfg rootIndex target scope direction plaintext).run (chosen, coinAfterH before) := by
      cases direction with
      | beaconToServer =>
          exact congrArg (fun (work : StateT (StateG CellService.Handle source Unit × StateH n source Unit Unit)
            (OracleComp CellSpec) (Option RawCtxSourceSend.Encrypted)) => work.run (chosen, coinAfterH before))
              (simulateQ_spec_query (impl := low) (.inl (.inr (.beaconSend 0 plaintext))))
      | serverToBeacon =>
          exact congrArg (fun (work : StateT (StateG CellService.Handle source Unit × StateH n source Unit Unit)
            (OracleComp CellSpec) (Option RawCtxSourceSend.Encrypted)) => work.run (chosen, coinAfterH before))
              (simulateQ_spec_query (impl := low) (.inl (.inr (.serverSend 1#u64 plaintext))))
    change (actual.1, (scopedSenderAfterH scope direction plaintext actual.1 (coinAfterH before) chosen, actual.2)) ∈
      support (simulateQ cells ((simulateQ low (testSendLow handle plaintext)).run (chosen, coinAfterH before)))
    rw [normalize]
    exact sent
  · simp only [mem_support_pure_iff]
    rfl

/-- The actual first Test retains the original bit/handle/count-one ledger, fresh/read fields and both actual client ticks. -/
theorem test_after_fields (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (value : Fin 2) (reply : Option RawCtxSourceSend.Encrypted)
    (before : StateH n source Unit Unit) (client : StateG CellService.Handle source Unit) :
    let after := testAfterH direction value reply before client
    after.ledger.ledger.test = some ⟨decide (value = (1 : Fin 2)),
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩ ∧
    after.ledger.ledger.fresh = client.ledger.ledger.fresh ∧ after.roots = client.roots ∧
    after.history.position = client.history.position + 2 ∧
    after.history.observations = client.history.observations ∧ after.flag = client.flag := by
  cases direction <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The single Test snapshot uses the SAME incoming Test scope and pre-send view after the actual coin, not a fabricated later state. -/
theorem test_after_snapshot (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (value : Fin 2) (reply : Option RawCtxSourceSend.Encrypted)
    (before : StateH n source Unit Unit) (client : StateG CellService.Handle source Unit) :
    let scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope :=
      ⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
        client.ledger.transcript.length + client.history.observations.length⟩
    let current := viewH (maskNativeH (coinAfterH before).1.1)
    (testAfterH direction value reply before client).snapshots =
      client.snapshots ++ [⟨scope, current.depth scope,
        client.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle),
        current.roster⟩] := by
  cases direction <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.testClientH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.testClientH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_test_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.testAfterH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.testAfterH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_test_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_test_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_after_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_after_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_after_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_after_snapshot
