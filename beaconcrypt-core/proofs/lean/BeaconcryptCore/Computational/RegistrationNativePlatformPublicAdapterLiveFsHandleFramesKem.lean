-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesViewSource
/-! Public KEM disclosure uses the original private pool query at false exposure. The exact provider state is retained without a native getter mask, candidate evaluation or additional decapsulation premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleRecords (sourceWord)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput)

theorem byte_kem_route (handle : Nat) (before : StateB n source P KemSK) :
    (byteExpand cfg index root (.inr handle)).run before =
      (sourceWord cfg index root false (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))).run before := by
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed]
  have packed := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge false)
    (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index root)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks
      (.inr handle)) before.1 before.2
  have regrouped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) packed
  simpa only [sourceWord, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    simulateQ_spec_query, Functor.map_map, Prod.mk.eta, id_map'] using regrouped

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem kem_word_source (handle : Nat) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) (.kem handle))).run before) =
      (wordB cfg index target root (.kem handle)).run (projW cfg.setup.source root before) := by
  simp only [tau, simulateQ_spec_query, wordH, wordB, lower]
  rw [byte_kem_route cfg index root handle (projW cfg.setup.source root before)]
  simpa only [kemQueryH, sourceWord] using
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_leaf_source cfg index root false
      (.inl (.reveal handle)) before

theorem kem_inv (handle : Nat) (before : StateH n source P KemSK)
    (result : Option KemSK × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ (cells cfg root)
      ((kemQueryH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle).run before))) :
    InvW cfg.setup.hmac result.2 :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.referenceFrame_inv cfg.setup.hmac before result.2 prior
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey
      cfg.challenge false (.inr (.inl (.reveal handle))) before result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.byte_kem_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.byte_kem_route
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.kem_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.kem_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.kem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.kem_inv
