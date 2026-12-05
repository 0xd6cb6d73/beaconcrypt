-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsStore
/-! Native field frames and the original uniform-counter mask preserve the private root invariant. Exact Get/Put and Server root-request equations retain the actual pre-leaf boundary before any receipt is saved. -/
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

/-- A native update that preserves its literal roots and live storage preserves live reference coherence. -/
theorem live_native_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (cache : RootOracleH.QueryCache)
    (before after : NativeH n source P) (prior : LiveKnownH hmac cache before)
    (roots : after.roots = before.roots) (sessions : after.server.sessions = before.server.sessions) :
    LiveKnownH hmac cache after := by
  simpa only [LiveKnownH, roots, sessions] using prior

/-- Native field frames leave the private cache, provider and immutable receipts untouched. -/
theorem inv_native_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (before : StateH n source P KemSK)
    (after : NativeH n source P) (prior : InvW hmac before)
    (roots : after.roots = before.1.1.roots) (sessions : after.server.sessions = before.1.1.server.sessions) :
    InvW hmac ((after, before.1.2), before.2) :=
  ⟨prior.cacheKinds, live_native_frame hmac before.2.1 before.1.1 after prior.live roots sessions,
    prior.saved, prior.replies⟩

/-- The original native uniform-counter mask preserves the entire local root invariant. -/
theorem inv_mask (hmac : PqxdhSecretInputKdf.HmacSha512) (before : StateH n source P KemSK)
    (prior : InvW hmac before) : InvW hmac ((maskNativeH before.1.1, before.1.2), before.2) :=
  inv_native_frame hmac before (maskNativeH before.1.1) prior rfl rfl

/-- The actual native getter masks only the original counter and preserves provider, receipts and cache. -/
theorem get_native_run (before : StateH n source P KemSK) :
    getNativeH.run before = pure (maskNativeH before.1.1, ((maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [getNativeH, nativeWorkH, StateT.run, map_pure]

/-- The actual native setter stores the original mask while retaining all private non-native coordinates. -/
theorem put_native_run (after : NativeH n source P) (before : StateH n source P KemSK) :
    (putNativeH after).run before = pure ((), ((maskNativeH after, before.1.2), before.2)) := by
  simp only [putNativeH, nativeWorkH, StateT.run, map_pure]

/-- The actual Server root journal boundary performs the original mask and records no additional request. -/
theorem server_root_run (request : agreement.RootKdfRequest) (before : StateH n source P KemSK) :
    (serverRequestH (.root request)).run before = pure ((), ((maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [serverRequestH, StateT.run_bind, get_native_run, pure_bind, put_native_run,
    RegistrationWorldAgreement.recorded, List.append_nil]
  exact congrArg (fun native : NativeH n source P => (pure ((), ((native, before.1.2), before.2)) :
    OracleComp CellSpec (Unit × StateH n source P KemSK))) (maskNativeH_idempotent before.1.1)

/-- The actual Server root journal boundary preserves the full invariant before the leaf saves its snapshot. -/
theorem server_root_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (request : agreement.RootKdfRequest)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (prior : InvW hmac before) (supported : result ∈ support ((serverRequestH (.root request)).run before)) :
    InvW hmac result.2 := by
  rw [server_root_run request before, mem_support_pure_iff] at supported
  exact supported.symm ▸ inv_mask hmac before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_native_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_native_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_native_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_native_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.inv_mask]
