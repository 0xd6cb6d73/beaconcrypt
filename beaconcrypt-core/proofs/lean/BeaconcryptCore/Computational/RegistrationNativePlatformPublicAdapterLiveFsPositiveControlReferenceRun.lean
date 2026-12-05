-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRetentionSupport
/-! Exact actual reference-client run equations retain the original driver lift and replay-aware terminal retention. Both nested interpretations keep the complete observation/H poststate, and the client continues from its own reached driver state with every Rust outcome preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (reserve : StateT P ProbComp Bool)
variable (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
local notation "handler" => acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
  cfg.pairs cfg.publicKey cfg.challenge exposed reserve index ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
local notation "cells" => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins

/-- The literal actual fresh reference client with its complete observed state and same World interpretation. -/
noncomputable def referenceClientRun (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK) :=
  simulateQ cells ((simulateQ handler (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client server .Fresh authenticated)).run before)

/-- The actual completed Server retention continuation executes the same current-state store and retains its observation carrier. -/
theorem reference_finish_run (word : RegistrationNativeSecretWord.Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (before : List (Option Handle) × StateH n source P KemSK) :
    simulateQ cells ((simulateQ handler (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish (.ok (.completed word (.server ready))))).run before) =
      (fun actual => (actual.1, (before.1, actual.2))) <$>
        simulateQ cells ((retainReferenceH ready).run before.2) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, acceptHandlerH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, simulateQ_map]

/-- The actual reference client binds the original full driver to its original continuation from that driver's complete reached state. -/
theorem reference_client_run (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK) :
    referenceClientRun cfg reserve exposed index world stop server authenticated before = (do
      let entry ← simulateQ cells ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated)).run before)
      simulateQ cells ((simulateQ handler (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry.1)).run entry.2)) := by
  simp only [referenceClientRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_driver_channel]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.referenceClientRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.referenceClientRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_finish_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_client_run
