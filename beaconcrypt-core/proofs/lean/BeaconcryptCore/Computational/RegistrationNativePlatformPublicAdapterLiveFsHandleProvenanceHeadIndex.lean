-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceHeadFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplitStack
/-! The original byte indexOf reads exactly the same source head coordinate and permanent chronology as the same-run observer. Its selected finite index is equivalent to the head root constructor, with exact optional-head and owner-kind behavior derived from the initialized joint invariant. -/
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

open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)

theorem headTag_project (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (state : StateG RootO source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.headTag (mapClientG (realizeRootO crypto root) state) =
      headTagO state := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.headTag, mapClientG, List.head?_map, headTagO]
  cases state.snapshots.head? with
  | none => rfl
  | some snapshot =>
      simp only [Option.map_some, Option.bind_some, mapSnapshotG]
      cases snapshot.origin <;> rfl

def HeadRootH (state : StateG Handle source KemSK) : Prop :=
  ∃ snapshot, state.snapshots.head? = some snapshot ∧ ∃ info, snapshot.origin = some info ∧ info.root = .root

theorem headRoot_erase (state : StateG RootO source KemSK) :
    HeadRootH (mapClientG Prod.fst state) ↔ HeadRootO state := by
  cases head : state.snapshots.head? with
  | none => simp [HeadRootH, HeadRootO, mapClientG, List.head?_map, head]
  | some snapshot =>
      cases origin : snapshot.origin <;>
        simp [HeadRootH, HeadRootO, mapClientG, List.head?_map, head, mapSnapshotG, mapInfoG, origin]

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

theorem indexOf_project {Value : Type} (N : Nat) (root : RootOutput) (value : Value)
    (state : ClientStateO n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf N (value, projectClientO cfg root state) =
      (headTagO state.1).bind (fun coordinate => RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.finIndex
        N coordinate (labelsH state.2.1.1.2.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf, projectClientO, headTag_project,
    projectWordO, projW, renderWord, labels_render]

theorem indexOf_project_iff {Value : Type} {N : Nat} (index : Fin N) (root : RootOutput) (value : Value)
    (state : ClientStateO n source P KemSK) (prior : JointInvO cfg.setup.hmac index.val state) :
    RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf N (value, projectClientO cfg root state) = some index ↔
      HeadRootH (eraseClientO state).1 := by
  rw [indexOf_project]
  exact (headRoot_index_iff index (labelsH state.2.1.1.2.2) state.1 prior.origins).trans (headRoot_erase state.1).symm

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

theorem initialized_head_index {Value R : Type} {N : Nat} (index : Fin N)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (result : Value × ClientStateO n source P KemSK)
    (supported : result ∈ support (initializedObserver cfg index.val target bounds previous ready adversary))
    (root : RootOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf N (result.1, projectClientO cfg root result.2) = some index ↔
      HeadRootH (eraseClientO result.2).1 :=
  indexOf_project_iff cfg index root result.1 result.2
    (initializedObserver_inv cfg index.val target bounds previous ready adversary result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headTag_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headTag_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.indexOf_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.indexOf_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.HeadRootH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.HeadRootH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headRoot_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headRoot_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.indexOf_project_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.indexOf_project_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initialized_head_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initialized_head_index
