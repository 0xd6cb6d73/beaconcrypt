-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication
/-! The complete effectful Init publication preserves the fine request-journal quotient when its actual crypto callbacks and writer do. All Core resume, publication and failure gates are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationNativePlatformBeaconPublication
open RegistrationBeaconInitExecutor (Spec Result edRank ed_rank)
variable {Owner Auxiliary Encoded Input : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
local notation "M" => RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.M Owner Auxiliary m

attribute [local irreducible] registration.BeaconInitHash.resume registration.BeaconEd25519Signing.resume

private theorem continue_frame (action : RustM Input) (next : Input → M (RustM (Result Encoded)))
    (quiet : ∀ input, Frame (next input)) : Frame (continueWith action next) := by
  cases action <;> first | exact quiet _ | exact pure_frame _

theorem ready (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Frame (encode view)) (pending : registration.BeaconInitReady) :
    Frame (RegistrationNativePlatformBeaconPublication.ready encode pending) := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply continue_frame
  intro view
  exact bind_frame _ _ (quiet view) (fun _ => pure_frame _)

theorem hash (impl : QueryImpl Spec M) (calls : ∀ query, Frame (impl query))
    (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Frame (encode view)) (pending : registration.BeaconInitHash) : Frame (fromHash impl encode pending) := by
  unfold fromHash
  apply continue_frame
  intro request
  apply bind_frame _ _ (calls _)
  intro digest
  apply continue_frame
  intro effect
  cases effect <;> first | exact ready encode quiet _ | exact pure_frame _

theorem ed (impl : QueryImpl Spec M) (calls : ∀ query, Frame (impl query))
    (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Frame (encode view)) (pending : registration.BeaconEd25519Signing) : Frame (fromEd impl encode pending) := by
  rw [fromEd.eq_def]
  apply continue_frame
  intro request
  apply bind_frame _ _ (calls _)
  intro actual
  cases resumed : pending.resume actual with
  | fail error | div => exact pure_frame _
  | ok effect =>
    cases effect with
    | Ed25519SigningRequested next => exact ed impl calls encode quiet next
    | HashRequested next => exact hash impl calls encode quiet next
    | _ => exact pure_frame _
termination_by edRank pending
decreasing_by exact ed_rank pending actual next resumed

theorem begin (impl : QueryImpl Spec M) (calls : ∀ query, Frame (impl query))
    (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Frame (encode view)) (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin) :
    Frame (RegistrationNativePlatformBeaconPublication.begin impl encode control inputs coins pin) := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply continue_frame
  intro effect
  cases effect <;> first | exact ed impl calls encode quiet _ | exact pure_frame _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.ready
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.hash
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.ed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.ed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.begin
