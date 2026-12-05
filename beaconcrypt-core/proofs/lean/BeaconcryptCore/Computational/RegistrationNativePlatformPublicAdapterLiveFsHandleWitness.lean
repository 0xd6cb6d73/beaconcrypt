-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessGames
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessInvGame
/-! The original private-index byte event and the keyed production-world Handle event have exactly the same adaptive game on the actual provenance layer. Its original invariant is preserved internally. The exported hybrid games retain literal startup and the final target-material probe, keeping key exclusion for the later CTX analysis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhSecretInputKdf PqxdhDeploymentInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime cells)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
  (ClientStateO projectClientO eraseClientO provenanceLayer taggedClientB)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

/-- The actual complete tagged source game equals the keyed event of the same complete observer run. -/
theorem provenance_game (cfg : Runtime n source P KemSK E base) (budget : Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool)
    (serverKid : U64) (bounds : FreshBounds) (refused : Option Nat) (sample : ProbComp RootOutput)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value)
    (before : ClientStateO n source P KemSK)
    (initial : (provenanceLayer cfg index.val target serverKid bounds refused).inv before) :
    (sample >>= fun root => eventB cfg budget filter guess target index winning <$>
      (simulateQ (taggedClientB cfg index.val target serverKid bounds refused root) work).run
        (projectClientO cfg root before)) =
    (sample >>= fun root =>
      (fun point => CellService.eventK cfg.setup.source (CellService.ofRoot cfg.setup.source root)
        (okAt cfg.setup.source.crypto budget filter guess target index winning)
        (spanAt cfg.setup.source.crypto budget target index) (candsAt budget target index)
        (tposAt cfg.setup.source.crypto budget target index) (Prod.map id eraseClientO point)) <$>
      simulateQ (cells cfg root)
        ((simulateQ (provenanceLayer cfg index.val target serverKid bounds refused).implH work).run before)) := by
  exact layer_game_inv (provenanceLayer cfg index.val target serverKid bounds refused) sample work before initial
    (eventB cfg budget filter guess target index winning)
    (fun root point => CellService.eventK cfg.setup.source (CellService.ofRoot cfg.setup.source root)
      (okAt cfg.setup.source.crypto budget filter guess target index winning)
      (spanAt cfg.setup.source.crypto budget target index) (candsAt budget target index)
      (tposAt cfg.setup.source.crypto budget target index) (Prod.map id eraseClientO point))
    (fun root point prior => decisionG_source cfg budget filter guess target index winning
      serverKid bounds refused root point prior)

#guard_full_output_values okAt includes [selectionH, publicGate]
#guard_full_output_values okAt excludes [CellService.keyAt, CellService.targetMaterial, CellService.ofRoot,
  CellService.realize, RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf,
  RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh]
#guard_full_output_values candsAt includes [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known,
  RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues,
  RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock, RawCtxSelectedQueryTrace.rootVector]
#guard_full_output_values decisionG_source includes [
  RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.indexOf_project_iff,
  projected_client, client_kinds_map, handle_agreement]
#guard_full_output_values layer_game_inv includes [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.run,
  OracleComp.bind_congr_of_forall_mem_support, OracleComp.simulateQ_run_preserves_inv_of_query]
#guard_full_output_values provenance_game includes [layer_game_inv, decisionG_source]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.provenance_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.provenance_game
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
