-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsPayloadRun
/-! Original initial and ratchet KDF record callbacks retain their actual chronological markers and complete native state. The ratchet callback charges the original native KDF once and preserves the shared cache. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The literal original initial callback supplies its production reply and appends the initial marker without a native KDF charge. -/
theorem record_initial_run (request : ratchet.InitialRatchetKdfRequest) :
    recordCallbacksH (n := n) (source := source) (P := P) setup codec (.initialKdf request) =
      (fun _ => core.option.Option.Some (RawCtxSourceHkdf.initialResponse setup.source.crypto request)) <$>
        (recordKindH .initialKdf false : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit) := by
  simp only [recordCallbacksH, RegistrationRecordPrimitives.callbacks, simulateQ_pure, pure_bind, bind_pure_comp, RegistrationWorldAgreement.recordCall]

/-- The literal original ratchet callback supplies its production reply and performs exactly the actual KDF charge and marker. -/
theorem record_ratchet_run (request : ratchet.SymmetricRatchetKdfRequest) :
    recordCallbacksH (n := n) (source := source) (P := P) setup codec (.ratchetKdf request) =
      (fun _ => core.option.Option.Some (RawCtxSourceHkdf.response setup.source.crypto request)) <$>
        (recordKindH .ratchetKdf true : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit) := by
  funext before
  simp only [recordCallbacksH, RegistrationRecordPrimitives.callbacks, simulateQ_map, simulateQ_spec_query,
    MldsaSharedNative.recordLift, sharedH, primitiveH, worldWorkH, nativeWorkH,
    PqxdhRecordLiftWorld.primitives, PqxdhDeploymentNative.primitives,
    RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter, QueryImpl.compose,
    RawCtxSharedPrimitive.nativeImpl, RawCtxSourceHkdf.kdfImpl,
    StateT.run, bind_apply, map_apply, pure_apply, simulateQ_pure, recordKindH, RegistrationWorldAgreement.recordCall,
    bind_pure_comp, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.record_initial_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.record_initial_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.record_ratchet_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.record_ratchet_run
