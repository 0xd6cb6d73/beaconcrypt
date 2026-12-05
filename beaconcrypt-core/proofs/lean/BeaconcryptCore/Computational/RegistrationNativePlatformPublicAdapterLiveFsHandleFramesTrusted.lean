-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesLiteral
/-! Certified literal Beacon leaves retain their exact World, classical and public pool source executions. Adaptive composition keeps the complete local result and reached private Word state without a method equality premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)
local notation "trustedH" => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created
  cfg.selected cfg.pairs cfg.publicKey cfg.challenge
local notation "old" => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld
  (n := n) (source := source) (E := E) (KemSK := KemSK)

theorem trusted_query_source (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.Literal (KemSK := KemSK) query)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((trustedH query).run before) =
      (simulateQ (literalSource cfg index root exposed) (old query)).run
        (projW cfg.setup.source root before) := by
  rcases query with world | other | pool | encapsulation
  · simpa only [trustedCreateH, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      simulateQ_spec_query, literalSource] using world_leaf_source cfg index root exposed world before
  · simpa only [trustedCreateH, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      simulateQ_spec_query, literalSource, RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord] using
      RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.other_leaf_source cfg index root exposed other before
  · cases pool with
    | create =>
        simpa only [trustedCreateH, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
          QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
          simulateQ_spec_query, literalSource, RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord,
          kemQueryH, kemProviderH] using
          RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_leaf_source cfg index root exposed (.inl .create) before
    | reveal handle =>
        simpa only [trustedCreateH, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
          QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
          simulateQ_spec_query, literalSource, RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord,
          kemQueryH, kemProviderH] using
          RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_leaf_source cfg index root exposed (.inl (.reveal handle)) before
    | decapsulate handle ciphertext => exact False.elim allowed
  · exact False.elim allowed

theorem trusted_program_source {Value : Type}
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (safe : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.Literal (KemSK := KemSK)))
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ trustedH work).run before) =
      (simulateQ (literalSource cfg index root exposed) (simulateQ old work)).run
        (projW cfg.setup.source root before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, map_bind]
      rw [← trusted_query_source cfg index root exposed query head before, bind_map_left]
      exact bind_congr fun result => ih result.1 (tail result.1) result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.trusted_program_source
