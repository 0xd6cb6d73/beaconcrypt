-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlTestSnapshot
/-! The actual post-Test public reads keep their returned values, chronological history and complete reached H state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat} {E I : Type} {base : OracleSpec I}

/-- The original live sending-chain read at depth three passes the actual depth-two stop and returns its SAME later chain, with the exact masked H state. -/
theorem chain_three_read_run (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (before : StateH n source Unit Unit) (started : SenderAt direction 3 before) :
    simulateQ (CellService.impl cfg.setup.source (controlWorld direction) (stopFrom direction 2) + CellService.coins)
      ((readQueryH cfg.created cfg.credential target transcript (.sendChain (sender direction))).run before) =
      pure (.value (some (.chain (RawCtxFreshChainCut.concreteChain (controlWord 0)))),
        ((maskNativeH before.1.1, before.1.2), before.2)) := by
  obtain ⟨kernel, found, counter, chain⟩ := sender_kernel_at direction 3 before started
  change simulateQ _ (do
    let reply ← readAfterPolicyH cfg.created cfg.credential target transcript
      (.sendChain (sender direction)) (maskNativeH before.1.1)
    pure (reply, ((maskNativeH before.1.1, before.1.2), before.2))) = _
  simp only [readAfterPolicyH, policyH, Bool.false_eq_true, ↓reduceIte]
  rw [found]
  simp only [chain, chainHandle, CellService.ofLib, emitHandleH]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query]
  have actual : (CellService.impl cfg.setup.source (controlWorld direction) (stopFrom direction 2) + CellService.coins)
      (.inl (.reveal direction 3)) = pure (.value (controlWord 0)) :=
    controlWorld_later_read cfg.setup.source direction
  rw [actual]
  rfl

private theorem client_read_answered (cfg : Runtime n source Unit Unit E base)
    (cells : QueryImpl CellSpec ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source Unit)
    (before after : StateH n source Unit Unit)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source Unit))
    (answered : simulateQ cells ((readQueryH cfg.created cfg.credential target
      client.ledger.ledger.transcript request).run before) = pure (.value reply, after)) :
    simulateQ cells ((RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
        cfg.setup.source.crypto serverKid bounds refused)
      (wordH cfg rootIndex target) (.inr request)).run (client, before)) =
      pure (reply, ({client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
        request reply client.history)}, after)) := by
  let ask : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
        (List (Option CellService.Handle)) source Unit)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source Unit) :=
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source Unit).query
        (.read client.ledger.ledger.transcript request)
  let tail := RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK
    (Root := CellService.Handle) (ObsT := List (Option CellService.Handle)) refused request client
  have step : simulateQ (wordH cfg rootIndex target) ask =
      readQueryH cfg.created cfg.credential target client.ledger.ledger.transcript request :=
    simulateQ_spec_query (impl := wordH cfg rootIndex target) _
  have normal : simulateQ (wordH cfg rootIndex target) (ask >>= tail) =
      (readQueryH cfg.created cfg.credential target client.ledger.ledger.transcript request >>= fun result =>
        simulateQ (wordH cfg rootIndex target) (tail result)) := by
    rw [simulateQ_bind, step]
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, simulateQ_map]
  change (fun actual => (actual.1.1, (actual.1.2, actual.2))) <$>
    simulateQ cells ((simulateQ (wordH cfg rootIndex target) (ask >>= tail)).run before) = _
  rw [normal, StateT.run_bind, simulateQ_bind, answered]
  simp only [pure_bind, tail, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK,
    simulateQ_pure, StateT.run_pure, map_pure]

/-- The original client records the SAME returned later chain in its chronological history and keeps the full reached masked H state. -/
theorem client_chain_three_run (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source Unit)
    (before : StateH n source Unit Unit) (started : SenderAt direction 3 before) :
    simulateQ (CellService.impl cfg.setup.source (controlWorld direction) (stopFrom direction 2) + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          cfg.setup.source.crypto serverKid bounds refused)
        (wordH cfg rootIndex target) (.inr (.sendChain (sender direction)))).run (client, before)) =
      pure (some (.chain (RawCtxFreshChainCut.concreteChain (controlWord 0))),
        ({client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
          (.sendChain (sender direction)) (some (.chain (RawCtxFreshChainCut.concreteChain (controlWord 0)))) client.history)},
          ((maskNativeH before.1.1, before.1.2), before.2))) := by
  exact client_read_answered cfg _ rootIndex target serverKid bounds refused
    (.sendChain (sender direction)) client before _ _ (chain_three_read_run cfg direction target
      client.ledger.ledger.transcript before started)

/-- This is the original role's stored identity reply; the absent Beacon case remains None. -/
noncomputable def roleIdentityH (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (before : StateH n source Unit Unit) :
    Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source Unit) :=
  match direction with
  | .serverToBeacon => some (.identity cfg.created.seed)
  | .beaconToServer => (before.1.1.beacons[0]?).map fun owner => .identity owner.identitySeed

/-- Both original role identity queries return their actual stored reply under any same interpreter and preserve the whole masked H poststate. -/
theorem role_identity_read_run (cfg : Runtime n source Unit Unit E base)
    (cells : QueryImpl CellSpec ProbComp)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (before : StateH n source Unit Unit) :
    simulateQ cells
      ((readQueryH cfg.created cfg.credential target transcript (.identity (identity direction))).run before) =
      pure (.value (roleIdentityH cfg direction before), ((maskNativeH before.1.1, before.1.2), before.2)) := by
  have raw : (readQueryH cfg.created cfg.credential target transcript (.identity (identity direction))).run before =
      pure (.value (roleIdentityH cfg direction before), ((maskNativeH before.1.1, before.1.2), before.2)) := by
    cases direction <;> rfl
  rw [raw, simulateQ_pure]

/-- The original client notes that same private identity reply, including None, without erasing either its history or reached H state. -/
theorem client_role_identity_run (cfg : Runtime n source Unit Unit E base)
    (cells : QueryImpl CellSpec ProbComp)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source Unit)
    (before : StateH n source Unit Unit) :
    simulateQ cells
      ((RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          cfg.setup.source.crypto serverKid bounds refused)
        (wordH cfg rootIndex target) (.inr (.identity (identity direction)))).run (client, before)) =
      pure (roleIdentityH cfg direction before,
        ({client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
          (.identity (identity direction)) (roleIdentityH cfg direction before) client.history)},
          ((maskNativeH before.1.1, before.1.2), before.2))) := by
  exact client_read_answered cfg cells rootIndex target serverKid bounds refused
    (.identity (identity direction)) client before _ _ (role_identity_read_run cfg cells direction target
      client.ledger.ledger.transcript before)


/-- The original two-read suffix notes the actual chain and identity replies in order at the SAME full client and H states. -/
theorem client_post_reads_run (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source Unit)
    (before : StateH n source Unit Unit) (started : SenderAt direction 3 before) :
    simulateQ (CellService.impl cfg.setup.source (controlWorld direction) (stopFrom direction 2) + CellService.coins)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
          cfg.setup.source.crypto serverKid bounds refused)
        (wordH cfg rootIndex target)) (postReads direction)).run (client, before)) =
      pure ((), ({client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
        (.identity (identity direction)) (roleIdentityH cfg direction before)
          (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
            (.sendChain (sender direction)) (some (.chain (RawCtxFreshChainCut.concreteChain (controlWord 0))))
              client.history))}, ((maskNativeH before.1.1, before.1.2), before.2))) := by
  simp only [postReads, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  rw [client_chain_three_run cfg direction rootIndex target serverKid bounds refused client before started]
  simp only [pure_bind]
  rw [client_role_identity_run]
  simp only [pure_bind]
  cases direction <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_three_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_three_read_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_chain_three_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_chain_three_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.roleIdentityH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.roleIdentityH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.role_identity_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.role_identity_read_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_role_identity_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_role_identity_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_post_reads_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_post_reads_run
