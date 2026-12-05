-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessProjection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceJointLayer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit
/-! The original tagged decision with its literal private index restriction agrees with the keyed production-world event on the original same-run provenance invariant. Complete byte projection and complete Handle erasure are retained; owner-kind and selected-head constructor facts are derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhSecretInputKdf PqxdhDeploymentInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG projC decisionG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
  (ClientStateO JointInvO projectClientO eraseClientO provenanceLayer indexOf_project_iff mapClientG realizeRootO RootO HeadRootH)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value E I : Type} {base : OracleSpec I}

/-- The complete original tagged byte point, including token tags and the pin counter/cache. -/
abbrev BPoint (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK Value : Type) :=
  Value × (StateG RootT source KemSK ×
    (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RootCache))

variable [primitives : AdapterSealPrimitive.Operations]

open Classical in
/-- The literal original decisionTagged conjoined with the literal original indexOf restriction. -/
noncomputable def eventB (cfg : Runtime n source P KemSK E base) (budget : Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (point : BPoint n source P KemSK Value) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsRootSplit.decisionTagged (setup := cfg.setup)
      budget filter guess target winning point &&
    decide (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf (budget.accept + budget.finish) point = some index)

open Classical in
/-- The approved invariant-state agreement for the actual provenance layer, with no additional caller premise. -/
theorem decisionG_source (cfg : Runtime n source P KemSK E base) (budget : Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool)
    (serverKid : U64) (bounds : FreshBounds) (refused : Option Nat) (root : RootOutput)
    (point : Value × ClientStateO n source P KemSK)
    (valid : (provenanceLayer cfg index.val target serverKid bounds refused).inv point.2) :
    eventB cfg budget filter guess target index winning
      (Prod.map id ((provenanceLayer cfg index.val target serverKid bounds refused).proj root) point) =
    CellService.eventK cfg.setup.source (CellService.ofRoot cfg.setup.source root)
      (okAt cfg.setup.source.crypto budget filter guess target index winning)
      (spanAt cfg.setup.source.crypto budget target index) (candsAt budget target index)
      (tposAt cfg.setup.source.crypto budget target index) (Prod.map id eraseClientO point) := by
  change JointInvO cfg.setup.hmac index.val point.2 at valid
  have restriction :
      decide (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf (budget.accept + budget.finish)
        (point.1, projectClientO cfg root point.2) = some index) =
      decide (HeadRootH (eraseClientO point.2).1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    exact indexOf_project_iff cfg index root point.1 point.2 valid
  change (decisionG cfg.setup.source budget filter guess target winning (point.1, point.2.1.ledger)
      (projC Prod.fst (mapClientG (realizeRootO cfg.setup.source root) point.2.1)) &&
    decide (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf (budget.accept + budget.finish)
      (point.1, projectClientO cfg root point.2) = some index)) = _
  rw [projected_client, restriction]
  exact handle_agreement cfg.setup.source budget filter guess target index winning root
    (Prod.map id eraseClientO point) (client_kinds_map (Prod.fst : RootO → CellService.Handle) point.2.1 valid.kinds)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.BPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.BPoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.eventB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.eventB
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.decisionG_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.decisionG_source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
