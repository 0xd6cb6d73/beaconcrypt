-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsDecision
/-! The fixed indexed byte getter is the actual original pinned Word ambient getter, with its complete native mask and private suffix retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open RegistrationNativePlatformPublicAdapterLiveFsHandleRecords (sourceWord byteAmbient byteMask source_word_ambient)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput)

theorem byte_expand_get_route (before : StateB n source P KemSK) :
    (byteExpand cfg index root (.inl (.inr (.inl ())))).run before =
      (simulateQ (sourceWord cfg index root true)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks
          (.inl (.inr (.inl ()))))).run before := by
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed]
  have packed := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge true)
    (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index root)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks
      (.inl (.inr (.inl ())))) before.1 before.2
  have regrouped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) packed
  simpa only [sourceWord, Functor.map_map, Prod.mk.eta, id_map'] using regrouped

theorem byte_get_run (before : StateB n source P KemSK) :
    (byteExpand cfg index root (.inl (.inr (.inl ())))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1, byteMask before) := by
  rw [byte_expand_get_route]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, simulateQ_spec_query]
  rw [source_word_ambient]
  simp only [byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure, byteMask]


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_expand_get_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_expand_get_route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_get_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_get_run
