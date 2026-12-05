-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessWitnessFactor
/-! On source-shaped handle states the original byte decision restricted to the head root constructor is exactly the keyed production-world event. The source joint invariant supplies the kind condition; the final provenance endpoint derives it internally. Missing selections keep their original false decision. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhDeploymentInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG projC decisionG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (ClientKinds HeadRootH)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (RecordFresh known)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Value P : Type}

open Classical in
/-- The restricted original byte decision retains exactly the root, both halves, lineage and target-key exclusions. -/
theorem handle_agreement (crypto : FixedHkdfSha512NoSaltSource) (budget : Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (root : RootOutput)
    (point : HPoint n source P KemSK Value) (kinds : ClientKinds point.2.1) :
    (decisionG crypto budget filter guess target winning (point.1, point.2.1.ledger)
        (projC (CellService.realize crypto (CellService.ofRoot crypto root)) point.2.1) &&
      decide (HeadRootH point.2.1)) =
    CellService.eventK crypto (CellService.ofRoot crypto root)
      (okAt crypto.crypto budget filter guess target index winning)
      (spanAt crypto.crypto budget target index) (candsAt budget target index)
      (tposAt crypto.crypto budget target index) point := by
  rw [decision_factor]
  cases found : selectionH crypto.crypto budget (point.1, point.2.1.ledger) point.2.1 with
  | none =>
    simp [okAt, found, CellService.eventK, CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event]
  | some selected =>
    have head := selection_root crypto.crypto budget (point.1, point.2.1.ledger) point.2.1 selected found
    by_cases chosen : selected.root = .root
    · have isRoot := head.mpr chosen
      have direction := selection_direction crypto.crypto budget (point.1, point.2.1.ledger)
        point.2.1 kinds selected found
      have fresh := world_fresh crypto root selected.kind selected.target.depth.val (known [] point.2.1.history)
      rw [direction] at fresh
      have bytePredicate : RecordFresh
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto
            (CellService.realize crypto (CellService.ofRoot crypto root)) selected).blocked [] point.2.1.history ↔
          ¬ ((CellService.ofRoot crypto root).root ∈ candsAt budget target index point ∨
            ∃ direction, ∃ earlier < spanAt crypto.crypto budget target index direction point,
              chainAt crypto ((CellService.ofRoot crypto root).start direction)
                ((CellService.ofRoot crypto root).cells direction) earlier ∈ candsAt budget target index point) ∧
          CellService.keyAt crypto (CellService.ofRoot crypto root)
            (selected.target.direction, selected.target.depth.val) ∉ candsAt budget target index point := by
        change RawCtxLiveLineage.FreshValues
          (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf crypto selected.kind
            (CellService.realize crypto (CellService.ofRoot crypto root) selected.root) selected.target.depth.val)
          (known [] point.2.1.history) ↔ _
        rw [chosen]
        simpa only [CellService.realize, CellService.ofRoot, candsAt, spanAt, found] using fresh
      apply Bool.eq_iff_iff.mpr
      simp [okAt, found, chosen, isRoot, CellService.eventK, CellService.event,
        RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, CellService.keyFree,
        tposAt, bytePredicate]
      aesop
    · have absent : ¬ HeadRootH point.2.1 := fun present => chosen (head.mp present)
      simp [okAt, found, chosen, absent, CellService.eventK, CellService.event,
        RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handle_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handle_agreement
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
