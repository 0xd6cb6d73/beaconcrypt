-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRetentionSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriverProgramLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsAcceptRetain
/-! Actual retained Server clients project their bounded entry and terminal retention to the original Current source. Every failure and completed value is retained without an extra completion or shape premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
local notation "currentH" => acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index
local notation "retainedH" => currentH ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
local notation "retainedB" => sourceCurrent cfg index pinned exposed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift

private theorem source_driver_channel {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) :
    simulateQ retainedB (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work) =
      simulateQ (sourceDriver cfg index pinned exposed) work := by
  rw [← QueryImpl.simulateQ_compose]
  have same : (retainedB ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift) =
      sourceDriver cfg index pinned exposed := by
    funext query before
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query]
    exact source_current_driver_run cfg index pinned exposed query before
  rw [same]

/-- The literal terminal retention continuation has the same reply and complete source state for every original entry result. -/
theorem accept_finish_source
    (entry : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ retainedH
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry)).run before) =
      (simulateQ retainedB (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry)).run
        (projectReference cfg.setup.source pinned before) := by
  cases entry with
  | ok outcome =>
      cases outcome with
      | native frame =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
            simulateQ_pure, StateT.run_pure, map_pure]
          rfl
      | completed word completion =>
          cases completion with
          | server ready =>
              simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_spec_query, QueryImpl.compose,
                RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
                acceptHandlerH] using current_retained_source cfg pinned index exposed ready before
          | rejected aborted =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_pure, StateT.run_pure, map_pure]
              rfl
          | beacon ready =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_pure, StateT.run_pure, map_pure]
              rfl
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, map_pure]
      rfl


/-- The actual client derives its bounded entry source correspondence before executing the literal terminal retention. -/
theorem accept_client_source
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ retainedH
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run before) =
      (simulateQ retainedB
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run
          (projectReference cfg.setup.source pinned before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, map_bind, accept_driver_channel, source_driver_channel]
  rw [← server_entry_source cfg index pinned exposed control status authenticated before prior]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  exact accept_finish_source cfg index pinned exposed actual.1 actual.2


/-- The concrete retained client under the actual Current handler has the exact same original source interpretation. -/
theorem current_client_source
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (simulateQ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (simulateQ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run
          (projectReference cfg.setup.source pinned before) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact accept_client_source cfg index pinned exposed control status authenticated before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_client_source
