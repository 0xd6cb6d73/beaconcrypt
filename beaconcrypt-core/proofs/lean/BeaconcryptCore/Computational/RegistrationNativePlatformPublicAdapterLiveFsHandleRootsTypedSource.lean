-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsControllerSource
/-! Erasing the private mathematical reference map recovers the original observed Word Accept while retaining replies, all observations and the complete byte state. -/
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

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The original typed Current source erases only its private reference map and keeps the complete observed Word execution. -/
theorem source_current_typed_erasure (packet : registration.InitPacket)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (fun result => (result.1, result.2.2)) <$>
      (simulateQ (sourceCurrent cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (roots, before) =
      (simulateQ (observedWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept cfg.checks packet)).run before := by
  have compared := congrArg (fun work => (simulateQ (observedWord cfg index pinned exposed) work).run before)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_source cfg.checks packet roots
      (n := n) (mlSource := source) (E := E) (KemSK := KemSK))
  simp only [simulateQ_map, StateT.run_map] at compared
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at compared
  simpa only [sourceCurrent, Functor.map_map, Prod.map_def, id_eq] using compared


/-- Complete actual typed Accept projects to the unchanged original observed Word source with every reached state field retained. -/
theorem current_typed_accept_byte (packet : registration.InitPacket)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectObserved cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before) =
      (simulateQ (observedWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept cfg.checks packet)).run
          (projectObserved cfg.setup.source pinned before) := by
  have compared := congrArg (fun work => (fun result => (result.1, result.2.2)) <$> work)
    (current_typed_accept_source cfg index pinned exposed packet before prior)
  simp only [Functor.map_map, Prod.map_def, id_eq, projectReference, projectObserved] at compared ⊢
  rw [source_current_typed_erasure] at compared
  exact compared


/-- Complete actual Accept has exactly the original Word reply, per-call observations and full byte state under the actual pinned compiler. -/
theorem accept_source (packet : registration.InitPacket) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map (Prod.map id (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source pinned))))
      (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
        ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge exposed cfg.reserveRegistration index packet).run before) =
      (simulateQ (sourceWord cfg index pinned exposed)
        ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
          (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept cfg.checks packet)).run [])).run
            (projW cfg.setup.source pinned before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
  have compared := congrArg (fun work => (fun result => ((result.1, result.2.1), result.2.2)) <$> work)
    (current_typed_accept_byte cfg index pinned exposed packet ([], before) prior)
  simpa only [acceptH, runObservedH, acceptObservedH, StateT.run, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq, projectObserved, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs,
    List.map_nil, observedWord] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_typed_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_typed_erasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_typed_accept_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_typed_accept_byte

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_source
