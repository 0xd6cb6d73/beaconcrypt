-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeFrame
/-! The actual replay-aware native retention wrapper is a pure transition through its original frontend Get and Put boundaries. Its complete private-state invariant follows from the reached Server completion and the actual storage operation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) : (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work :=
  by simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem get_apply (before : StateH n source P KemSK) :
    getNativeH before = pure (maskNativeH before.1.1, ((maskNativeH before.1.1, before.1.2), before.2)) := get_native_run before
private theorem put_apply (native : NativeH n source P) (before : StateH n source P KemSK) :
    putNativeH native before = pure ((), ((maskNativeH native, before.1.2), before.2)) := put_native_run native before
private theorem front_mask (native : NativeH n source P) :
    frontendPartH (maskNativeH native).server = frontendPartH native.server := rfl

/-- Reconstruction of the actual pure retained wrapper, including failure and divergence poststates. -/
noncomputable def retainedResult (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) : RustM (Option Nat) × StateH n source P KemSK :=
  match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) with
  | .fail error => (.fail error, ((maskNativeH before.1.1, before.1.2), before.2))
  | .div => (.div, ((maskNativeH before.1.1, before.1.2), before.2))
  | .ok (reply, after) => (.ok reply, ((maskNativeH { before.1.1 with server := withFrontendH before.1.1.server after }, before.1.2), before.2))

/-- The original frontend Get/body/Get/Put wrapper executes exactly this one pure retention transition. -/
theorem retain_reference_run (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    (retainReferenceH ready).run before = pure (retainedResult ready before) := by
  cases raw : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) <;>
    simp only [retainReferenceH, frontendWorkH, StateT.run, bind_apply, get_apply, put_apply,
      pure_apply, lift_apply, front_mask, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained,
      simulateQ_pure, map_pure, pure_bind, retainedResult, raw] <;> rfl


/-- Retention uses the locally reached completion's coherence and preserves the full private invariant. -/
theorem retainedResult_inv (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (prior : InvW hmac before)
    (known : KnownH hmac before.2.1 ready.reference (before.1.1.roots ready.reference)) :
    InvW hmac (retainedResult ready before).2 := by
  cases raw : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) with
  | fail error => simpa only [retainedResult, raw] using inv_mask hmac before prior
  | div => simpa only [retainedResult, raw] using inv_mask hmac before prior
  | ok result =>
      have coherent := retain_known hmac before.2.1 before.1.1.roots ready
        (frontendPartH before.1.1.server) (.ok result)
        ((live_stored hmac before.2.1 before.1.1).mp prior.live) known raw
      rcases result with ⟨reply, after⟩
      simpa only [retainedResult, raw] using inv_mask hmac
        (({ before.1.1 with server := withFrontendH before.1.1.server after }, before.1.2), before.2)
        ⟨prior.cacheKinds, (live_stored hmac before.2.1
          { before.1.1 with server := withFrontendH before.1.1.server after }).mpr coherent,
          prior.saved, prior.replies⟩

/-- Every supported actual native retention preserves the full invariant from the reached coherent Server completion. -/
theorem retain_reference_inv (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (prior : InvW hmac before)
    (known : KnownH hmac before.2.1 ready.reference (before.1.1.roots ready.reference))
    (supported : result ∈ support ((retainReferenceH ready).run before)) : InvW hmac result.2 := by
  rw [retain_reference_run ready before, mem_support_pure_iff] at supported
  exact supported.symm ▸ retainedResult_inv hmac ready before prior known

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_known, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_mask]
