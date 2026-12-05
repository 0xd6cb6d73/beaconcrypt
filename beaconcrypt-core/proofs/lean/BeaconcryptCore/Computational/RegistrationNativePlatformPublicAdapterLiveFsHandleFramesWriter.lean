-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTrustedFrame
/-! The configured stateful writer runs on the same reached external platform on both sides. Writing neither masks the native client nor replaces failures, and every private Word suffix remains intact. -/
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
private theorem map_apply {S A B : Type} (f : A → B) (work : StateT S ProbComp A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

theorem writer_source (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((platformWorkH (cfg.writer query)).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed
        (.inl (.inr (.writer query)))).run (projW cfg.setup.source root before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.source_word_ambient]
  simp only [platformWorkH, nativeWorkH, StateT.run, cells, simulateQ_map, coins_eval, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteAmbient, ambientB,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack, StateT.lift, bind_pure_comp, map_apply]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.writer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.writer_source
