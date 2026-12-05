-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceJointQuery
/-! The actual provenance Layer strengthens the original Word invariant with source token/cache coordinates, all current and ordered snapshot constructor origins and exact owner kinds. Its every-query preservation and complete byte projection are derived from the actual same-run observer. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (Layer)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

noncomputable def provenanceLayer (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :
    Layer (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) CellSpec RootOutput (ClientStateO n source P KemSK)
      (StateG RootT source KemSK × (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState
        (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache))
      (cells cfg) (taggedClientB cfg index target serverKid bounds refused) where
  implH := clientO cfg index target cfg.setup.source.crypto serverKid bounds refused
  inv := JointInvO cfg.setup.hmac index
  proj := projectClientO cfg
  preserves := fun root query state prior result supported =>
    joint_query_inv cfg index target cfg.setup.source.crypto serverKid bounds refused query state prior result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported)
  projects := fun root query state prior =>
    (observerLayer cfg index target serverKid bounds refused).projects root query state prior.word

theorem provenanceLayer_original (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (before : ClientStateO n source P KemSK)
    (prior : (provenanceLayer cfg index target serverKid bounds refused).inv before) :
    InvW cfg.setup.hmac (eraseClientO before).2 := prior.word.original

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.provenanceLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.provenanceLayer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.provenanceLayer_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.provenanceLayer_original
