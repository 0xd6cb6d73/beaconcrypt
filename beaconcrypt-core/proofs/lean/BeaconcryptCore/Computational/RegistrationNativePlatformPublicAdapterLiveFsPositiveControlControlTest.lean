-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlTestCoins
/-! The original Test uses its SAME actual coin/send, private scope, snapshot and complete reached client/H states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
section GenericScopedSend
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- This is the original selected public low send at the supplied actual Test scope and full current state. -/
noncomputable def scopedSenderH (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8) :
    StateT (StateG CellService.Handle source KemSK × StateH n source P KemSK) (OracleComp CellSpec)
      (Option RawCtxSourceSend.Encrypted) :=
  match direction with
  | .serverToBeacon => stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG last scope)
      (wordH cfg rootIndex target) (.inl (.inr (.serverSend 1#u64 plaintext)))
  | .beaconToServer => stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG last scope)
      (wordH cfg rootIndex target) (.inl (.inr (.beaconSend 0 plaintext)))

/-- The actual scoped private update keeps the original pre-call view and root table for its snapshot. -/
noncomputable def scopedSenderAfterH
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) : StateG CellService.Handle source KemSK :=
  match direction with
  | .serverToBeacon => afterLowG last scope (.inl (.inr (.serverSend 1#u64 plaintext))) reply []
      (viewH (maskNativeH before.1.1)) client
  | .beaconToServer => afterLowG last scope (.inl (.inr (.beaconSend 0 plaintext))) reply []
      (viewH (maskNativeH before.1.1)) client

omit [AdapterSealPrimitive.Operations] in
/-- The actual scoped send retains all pre-call client fields except the original history tick and snapshot append. -/
theorem scoped_sender_after_fields
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) :
    let after := scopedSenderAfterH scope direction plaintext reply before client
    after.ledger = client.ledger ∧ after.roots = client.roots ∧
    after.history = RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history ∧
    after.flag = client.flag := by
  cases direction <;> exact ⟨rfl, rfl, rfl, rfl⟩

omit [AdapterSealPrimitive.Operations] in
/-- The snapshot is exactly the original incoming scope, pre-call depth/roots and current public roster, independently of actual send success. -/
theorem scoped_sender_snapshot
    (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) :
    (scopedSenderAfterH (some scope) direction plaintext reply before client).snapshots =
      client.snapshots ++ [⟨scope, (viewH (maskNativeH before.1.1)).depth scope,
        client.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle),
        (viewH (maskNativeH before.1.1)).roster⟩] := by
  cases direction <;> rfl

private theorem rescope_server_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (keyId : U64) (plaintext : Slice U8) (reply : Option RawCtxSourceSend.Encrypted)
    (client reached : StateG CellService.Handle source KemSK) (before after : StateH n source P KemSK)
    (member : (reply, (reached, after)) ∈ support (simulateQ cells
      ((ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.serverSend keyId plaintext))).run
        (client, before)))) :
    (reply, (afterLowG last scope (.inl (.inr (.serverSend keyId plaintext))) reply []
      (viewH (maskNativeH before.1.1)) client, after)) ∈
      support (simulateQ cells ((stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG last scope)
        (wordH cfg rootIndex target) (.inl (.inr (.serverSend keyId plaintext)))).run
        (client, before))) := by
  let lowWork : OracleComp CellSpec
      ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × StateH n source P KemSK) :=
    (lowH cfg rootIndex (maskNativeH before.1.1).parsedAccepts (.inl (.inr (.serverSend keyId plaintext)))).run
      ((maskNativeH before.1.1, before.1.2), before.2)
  let upperWork : OracleComp CellSpec
      (Option RawCtxSourceSend.Encrypted × (StateG CellService.Handle source KemSK × StateH n source P KemSK)) :=
    (ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.serverSend keyId plaintext))).run
      (client, before)
  have normal : upperWork =
      (fun actual : (Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × StateH n source P KemSK =>
        (actual.1.1, (ordinaryAfterH (.serverSend keyId plaintext) actual.1.1 actual.1.2 before client, actual.2))) <$>
        lowWork := client_ordinary_h_run cfg rootIndex target serverKid bounds refused (.serverSend keyId plaintext) client before
  change (reply, (reached, after)) ∈ support (simulateQ cells upperWork) at member
  rw [normal, simulateQ_map, support_map] at member
  obtain ⟨actual, supported, equal⟩ := member
  have pair := congrArg (fun value => (value.1, value.2.2)) equal
  change (actual.1.1, actual.2) = (reply, after) at pair
  obtain ⟨replyEq, stateEq⟩ := Prod.mk.inj pair
  have lifted := client_low_h_supported cfg cells rootIndex target scope
    (.inl (.inr (.serverSend keyId plaintext))) client before actual supported
  rw [← replyEq, ← stateEq]
  convert lifted using 1
  rfl

private theorem rescope_beacon_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (owner : Nat) (plaintext : Slice U8) (reply : Option RawCtxSourceSend.Encrypted)
    (client reached : StateG CellService.Handle source KemSK) (before after : StateH n source P KemSK)
    (member : (reply, (reached, after)) ∈ support (simulateQ cells
      ((ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.beaconSend owner plaintext))).run
        (client, before)))) :
    (reply, (afterLowG last scope (.inl (.inr (.beaconSend owner plaintext))) reply []
      (viewH (maskNativeH before.1.1)) client, after)) ∈
      support (simulateQ cells ((stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG last scope)
        (wordH cfg rootIndex target) (.inl (.inr (.beaconSend owner plaintext)))).run
        (client, before))) := by
  let lowWork : OracleComp CellSpec
      ((Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × StateH n source P KemSK) :=
    (lowH cfg rootIndex (maskNativeH before.1.1).parsedAccepts (.inl (.inr (.beaconSend owner plaintext)))).run
      ((maskNativeH before.1.1, before.1.2), before.2)
  let upperWork : OracleComp CellSpec
      (Option RawCtxSourceSend.Encrypted × (StateG CellService.Handle source KemSK × StateH n source P KemSK)) :=
    (ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.beaconSend owner plaintext))).run
      (client, before)
  have normal : upperWork =
      (fun actual : (Option RawCtxSourceSend.Encrypted × List (Option CellService.Handle)) × StateH n source P KemSK =>
        (actual.1.1, (ordinaryAfterH (.beaconSend owner plaintext) actual.1.1 actual.1.2 before client, actual.2))) <$>
        lowWork := client_ordinary_h_run cfg rootIndex target serverKid bounds refused (.beaconSend owner plaintext) client before
  change (reply, (reached, after)) ∈ support (simulateQ cells upperWork) at member
  rw [normal, simulateQ_map, support_map] at member
  obtain ⟨actual, supported, equal⟩ := member
  have pair := congrArg (fun value => (value.1, value.2.2)) equal
  change (actual.1.1, actual.2) = (reply, after) at pair
  obtain ⟨replyEq, stateEq⟩ := Prod.mk.inj pair
  have lifted := client_low_h_supported cfg cells rootIndex target scope
    (.inl (.inr (.beaconSend owner plaintext))) client before actual supported
  rw [← replyEq, ← stateEq]
  convert lifted using 1
  rfl

end GenericScopedSend
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The SAME actually supported sender step has its original Test scope/snapshot without changing its actual reply or any reached H effect. -/
theorem control_scoped_send_step
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (depth : Nat) (bounded : depth ≤ 2) (plaintext : Slice U8)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (started : SenderAt direction depth before)
    (nonempty : (TranscriptAuthParts.absSlice plaintext).isEmpty = false)
    (small : (TranscriptAuthParts.absSlice plaintext).length ≤ 20) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual : Option RawCtxSourceSend.Encrypted × StateH n source Unit Unit,
      (actual.1, (scopedSenderAfterH scope direction plaintext actual.1 before client, actual.2)) ∈
        support (simulateQ cells
          ((scopedSenderH cfg rootIndex target scope direction plaintext).run (client, before))) ∧
      actual.1 ≠ none ∧ SenderAt direction (depth + 1) actual.2 ∧
      actual.2.1.1.beacons = before.1.1.beacons ∧ frontendImage actual.2 = frontendImage before ∧
      actual.2.1.1.roots = before.1.1.roots ∧ actual.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
      actual.2.1.2 = before.1.2 ∧ actual.2.2 = before.2 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source world stop + CellService.coins
  obtain ⟨actual, member, nonnull, next, beacons, front, roots, parsed, provider, cache⟩ :=
    control_client_send_step initial prepared world stop rootIndex target serverKid bounds refused
      direction depth bounded plaintext client before started nonempty small
  refine ⟨actual, ?_, nonnull, next, beacons, front, roots, parsed, provider, cache⟩
  cases direction with
  | serverToBeacon =>
      exact rescope_server_supported cfg cells rootIndex target serverKid bounds refused scope 1#u64 plaintext
        actual.1 client (senderAfterH .serverToBeacon plaintext actual.1 before client) before actual.2 member
  | beaconToServer =>
      exact rescope_beacon_supported cfg cells rootIndex target serverKid bounds refused scope 0 plaintext
        actual.1 client (senderAfterH .beaconToServer plaintext actual.1 before client) before actual.2 member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scopedSenderH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scopedSenderH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scopedSenderAfterH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scopedSenderAfterH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scoped_sender_after_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scoped_sender_after_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scoped_sender_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.scoped_sender_snapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_scoped_send_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_scoped_send_step
