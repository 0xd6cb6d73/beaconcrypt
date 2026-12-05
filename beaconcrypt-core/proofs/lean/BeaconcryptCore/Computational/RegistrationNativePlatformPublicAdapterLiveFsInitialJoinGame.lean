-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinDecision
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessInvGame
/-! The original byte decision and selected-index test agree on the same full initial provenance run. The unchanged root sample and initial callbacks are retained in the exact game equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime cells CellSpec wordH)
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag (byteDecision)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type}
variable {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}

open Classical in
/-- The actual byte decision is conjoined with exactly the private finite-index gate on the same result. -/
noncomputable def eventBI (cfg : Runtime n source P KemSK E base) (wire : RegistrationNativeWire.Wire)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (N : Nat) (index : Fin N)
    (point : Value × ByteStateOI n source P KemSK) : Bool :=
  byteDecision cfg.setup.source wire budget target winning guess bit point.1 (projCI Prod.fst point.2.1) &&
    decide (indexOfI N point = some index)

/-- Same-sample initial game agreement uses the internally preserved provenance invariant at each actual point. -/
theorem initial_provenance_game (cfg : Runtime n source P KemSK E base)
    (wire : RegistrationNativeWire.Wire)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (N : Nat) (index : Fin N)
    (sample : ProbComp RootOutput)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (before : ClientStateOI n source P KemSK)
    (initial : InitialInvOI cfg.setup.hmac index.val before) :
    (sample >>= fun root => eventBI cfg wire target winning guess bit N index <$>
      (simulateQ (initialTaggedClientB cfg index.val target bit root) work).run (projectInitialO cfg root before)) =
    (sample >>= fun root =>
      (fun point => eventK cfg.setup.source (ofRoot cfg.setup.source root)
        (okI cfg.setup.source wire budget target winning guess bit) spanI candsI tposI
        (Prod.map id eraseInitialO point)) <$>
      simulateQ (cells cfg root) ((simulateQ (initialObserver cfg index.val target bit) work).run before)) := by
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.layer_game_inv
    (initialProvenanceLayer cfg index.val target bit) sample work before initial
    (eventBI cfg wire target winning guess bit N index)
    (fun root point => eventK cfg.setup.source (ofRoot cfg.setup.source root)
      (okI cfg.setup.source wire budget target winning guess bit) spanI candsI tposI
      (Prod.map id eraseInitialO point))
    (fun root point valid => decisionI_source cfg wire budget target winning guess bit N index root point valid)

/-- Erasing only observer coordinates retains the same original complete initial handle run and event. -/
theorem initial_provenance_game_erased (cfg : Runtime n source P KemSK E base)
    (wire : RegistrationNativeWire.Wire)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (N : Nat) (index : Fin N)
    (sample : ProbComp RootOutput)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (before : ClientStateOI n source P KemSK)
    (initial : InitialInvOI cfg.setup.hmac index.val before) :
    (sample >>= fun root => eventBI cfg wire target winning guess bit N index <$>
      (simulateQ (initialTaggedClientB cfg index.val target bit root) work).run (projectInitialO cfg root before)) =
    (sample >>= fun root => eventK cfg.setup.source (ofRoot cfg.setup.source root)
        (okI cfg.setup.source wire budget target winning guess bit) spanI candsI tposI <$>
      simulateQ (cells cfg root)
        ((simulateQ (stack (initialG last (some target.2.val) bit) (wordH cfg index.val target)) work).run
          (eraseInitialO before))) := by
  rw [initial_provenance_game cfg wire target winning guess bit N index sample work before initial]
  congr 1
  funext root
  have erased := initialObserver_erase cfg index.val target bit work before
  have realized := congrArg (simulateQ (cells cfg root)) erased
  have same := congrArg (fun work => eventK cfg.setup.source (ofRoot cfg.setup.source root)
    (okI cfg.setup.source wire budget target winning guess bit) spanI candsI tposI <$> work) realized
  simpa only [simulateQ_map, Functor.map_map, Function.comp_def] using same

#guard_full_output_values eventBI includes [byteDecision, indexOfI]
#guard_full_output_values initial_provenance_game includes [RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.layer_game_inv, decisionI_source]
#guard_full_output_values initial_provenance_game_erased includes [initial_provenance_game, initialObserver_erase, simulateQ_map]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.eventBI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.eventBI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_provenance_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_provenance_game
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_provenance_game_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_provenance_game_erased

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
