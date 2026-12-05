-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceObserver
/-! Erasing private coordinates from the deterministic observer recovers every reply and the complete actual handle-client poststate, for arbitrary adaptive public programs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem wordO_erase (query : (VSpec Handle (List (Option Handle)) source KemSK).Domain)
    (before : WordStateO n source P KemSK) :
    Prod.map id Prod.fst <$> (simulateQ (wordO cfg index target) (tauG Prod.fst Prod.fst query)).run before =
      (wordH cfg index target query).run before.1 := by
  cases query <;> simp only [tauG, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_map]
  all_goals simp only [wordO, StateT.run, Functor.map_map, Prod.map_apply, id_eq, tagViewH_erase]
  all_goals change id <$> _ = _
  all_goals exact id_map _

noncomputable def clientO (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P)
      (StateT (ClientStateO n source P KemSK) (OracleComp CellSpec)) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastO crypto serverKid bounds refused)
    (wordO cfg index target)

def eraseClientO (state : ClientStateO n source P KemSK) :
    StateG Handle source KemSK × StateH n source P KemSK :=
  (mapClientG Prod.fst state.1, state.2.1)

theorem clientO_erase (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value)
    (before : ClientStateO n source P KemSK) :
    Prod.map id eraseClientO <$> (simulateQ (clientO cfg index target crypto serverKid bounds refused) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last crypto serverKid bounds refused)
        (wordH cfg index target)) work).run (eraseClientO before) :=
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_realize
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last crypto serverKid bounds refused)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastO crypto serverKid bounds refused)
    (tauG Prod.fst Prod.fst) (mapClientG Prod.fst)
    (fun query state => ledger_naturalG Prod.fst Prod.fst lastO
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last lastO_erase
      crypto serverKid bounds refused query state)
    (wordH cfg index target) (wordO cfg index target) Prod.fst
    (wordO_erase cfg index target) work before.1 before.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.eraseClientO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.eraseClientO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientO_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientO_erase
