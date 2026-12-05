-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSeededPublication
/-! An actual H identity disclosure reads the private seed of the owner stored in the current whole list. Its original mask and complete reached state remain exact, and the branch emits no cell query or new random draw. Client disclosure-history updates remain a separate continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable {budget : PqxdhDeploymentInterface.Budget}

/-- The literal identity branch returns the current stored private seed and the complete original masked poststate without a query. -/
theorem identity_read_run
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (index : Nat)
    (before : StateH n source P KemSK) :
    (readQueryH created credential target transcript (.identity (.beacon index))).run before =
      pure (.value ((before.1.1.beacons[index]?).map fun owner => .identity owner.identitySeed),
        ((maskNativeH before.1.1, before.1.2), before.2)) := by
  rfl


/-- Every fixed cell/coin interpreter preserves this exact query-free identity result and full poststate. -/
theorem identity_read_interpreted_run
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (index : Nat)
    (before : StateH n source P KemSK)
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp) :
    simulateQ impl ((readQueryH created credential target transcript (.identity (.beacon index))).run before) =
      pure (.value ((before.1.1.beacons[index]?).map fun owner => .identity owner.identitySeed),
        ((maskNativeH before.1.1, before.1.2), before.2)) := by
  rw [identity_read_run, simulateQ_pure]

/-- A present current owner returns its own chosen seed; the original mask retains the whole owner list. -/
theorem identity_read_owner
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (index : Nat)
    (before : StateH n source P KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[index]? = some owner)
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp) :
    simulateQ impl ((readQueryH created credential target transcript (.identity (.beacon index))).run before) =
      pure (.value (some (.identity owner.identitySeed)),
        ((maskNativeH before.1.1, before.1.2), before.2)) := by
  rw [identity_read_interpreted_run, found, Option.map_some]

section Runtime
variable {E I : Type} {base : OracleSpec I}
variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

set_option backward.isDefEq.respectTransparency false in
/-- The original client read continuation records that same private identity value in its real history, retaining every other client and H field. -/
theorem client_identity_read_run
    (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (refused : Option Nat) (index : Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK) :
    (simulateQ (wordH cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG (ObsT := List (Option CellService.Handle))
        refused (.identity (.beacon index))).run client)).run before =
    pure (((before.1.1.beacons[index]?).map (fun owner => .identity owner.identitySeed),
      { client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
        (.identity (.beacon index))
        ((before.1.1.beacons[index]?).map fun owner => .identity owner.identitySeed) client.history) }),
      ((maskNativeH before.1.1, before.1.2), before.2)) := by
  change (simulateQ (wordH cfg rootIndex target)
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
        (List (Option CellService.Handle)) source KemSK).query
      (.read client.ledger.ledger.transcript (.identity (.beacon index))) >>=
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused (.identity (.beacon index)) client)).run before = _
  rw [simulateQ_bind, simulateQ_spec_query]
  simp only [wordH, StateT.run_bind]
  rw [identity_read_run cfg.created cfg.credential target client.ledger.ledger.transcript index before]
  simp only [pure_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK,
    simulateQ_pure, StateT.run_pure]

/-- The same complete client history and H state survive interpretation in every original fixed cell World and coin handler. -/
theorem client_identity_read_interpreted_run
    (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (refused : Option Nat) (index : Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK)
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp) :
    simulateQ impl ((simulateQ (wordH cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG (ObsT := List (Option CellService.Handle))
        refused (.identity (.beacon index))).run client)).run before) =
    pure (((before.1.1.beacons[index]?).map (fun owner => .identity owner.identitySeed),
      { client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
        (.identity (.beacon index))
        ((before.1.1.beacons[index]?).map fun owner => .identity owner.identitySeed) client.history) }),
      ((maskNativeH before.1.1, before.1.2), before.2)) := by
  rw [client_identity_read_run, simulateQ_pure]

/-- Actual current-owner presence discharges the seed value in the real client note; no public-key inversion is used. -/
theorem client_identity_read_owner
    (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (refused : Option Nat) (index : Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[index]? = some owner)
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp) :
    simulateQ impl ((simulateQ (wordH cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG (ObsT := List (Option CellService.Handle))
        refused (.identity (.beacon index))).run client)).run before) =
    pure ((some (.identity owner.identitySeed),
      { client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
          (.identity (.beacon index)) (some (.identity owner.identitySeed)) client.history) }),
      ((maskNativeH before.1.1, before.1.2), before.2)) := by
  rw [client_identity_read_interpreted_run, found, Option.map_some]

set_option backward.isDefEq.respectTransparency false in
/-- Two actual repeated identity reads keep both history entries and the same stored reply, with the exact original idempotent H mask. -/
theorem client_repeated_identity_reads_run
    (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (refused : Option Nat) (index : Nat)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK) :
    let request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request.identity (.beacon index)
    let reply := (before.1.1.beacons[index]?).map fun owner =>
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.identity owner.identitySeed :
        RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)
    (simulateQ (wordH cfg rootIndex target)
      ((do
        let _ ← RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG
          (ObsT := List (Option CellService.Handle)) refused request
        RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG
          (ObsT := List (Option CellService.Handle)) refused request).run client)).run before =
    pure ((reply,
      { client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply
          (RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply client.history)) }),
      ((maskNativeH before.1.1, before.1.2), before.2)) := by
  dsimp only
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind]
  rw [client_identity_read_run cfg rootIndex target refused index client before]
  simp only [pure_bind]
  rw [client_identity_read_run]
  simp only [maskNativeH_idempotent]
  rfl

end Runtime

/-- Repeating the actual identity reply preserves both chronological observations, including their distinct original positions. -/
theorem identity_read_notes_both (index : Nat) (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.identity (.beacon index)) reply
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.identity (.beacon index)) reply history)).observations =
      history.observations ++ [(history.position, .identity (.beacon index), reply),
        (history.position + 1, .identity (.beacon index), reply)] := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.note, List.append_assoc, List.singleton_append]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_interpreted_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_interpreted_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_identity_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_identity_read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_identity_read_interpreted_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_identity_read_interpreted_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_identity_read_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_identity_read_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_repeated_identity_reads_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_repeated_identity_reads_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_notes_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity_read_notes_both
