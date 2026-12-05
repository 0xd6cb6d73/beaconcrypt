-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! The saved Beacon owner supplies the original classical operands and KEM handle. Non-root callbacks retain the exact original sampler, provider state and complete projected Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)



variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The actual saved-owner classical callback runs the identical original source sampler. -/
theorem beacon_classical_source (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
        (.inl (.inl query))).run before) =
      (simulateQ (sourceWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime
          (.inl (.inl query)))).run (projW cfg.setup.source root before) := by
  exact beacon_coins_source cfg index root exposed _ before

/-- The actual saved-owner private KEM callback retains the complete original early-provider execution. -/
theorem beacon_kem_source
    (query : (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK +
      RegistrationNativeSecretWordKemInterface.WordEncapSpec).Domain)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
        (.inl (.inr query))).run before) =
      (simulateQ (sourceWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime
          (.inl (.inr query)))).run (projW cfg.setup.source root before) := by
  simpa only [beaconKernelH, RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query, sourceWord] using
    kem_leaf_source cfg index root exposed query before

/-- Every actual ordinary Beacon agreement callback uses its original saved owner and source program. -/
theorem beacon_core_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before) =
      (simulateQ (sourceWord cfg index root exposed)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))).run
            (projW cfg.setup.source root before) := by
  rcases query with ⟨request, word⟩
  cases request with
  | convertPublic key =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query] using
        beacon_classical_source cfg index root exposed owner oneTime (.convertPublic key) before
  | convertSecret role =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query] using
        beacon_classical_source cfg index root exposed owner oneTime (.convertSecret role) before
  | generate role =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query] using
        beacon_classical_source cfg index root exposed owner oneTime (.generate role) before
  | dh request =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query] using
        beacon_classical_source cfg index root exposed owner oneTime (.dh request) before
  | root request => exact False.elim ordinary
  | encapsulate key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
  | decapsulate ciphertext =>
      cases ciphertext with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
            simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
      | some ciphertext =>
          have compared := congrArg (fun work => Prod.map RegistrationAgreementRoot.nativeOption id <$> work)
            (beacon_kem_source cfg index root exposed owner oneTime
              (.inl (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext))) before)
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
            simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] at compared ⊢
          convert compared using 1; rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_classical_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_classical_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_kem_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_kem_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_core_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_core_source
