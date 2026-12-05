-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCreateSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter
/-! The actual platform lens preserves pure computations and sequential source composition while retaining its complete reached state. These exact equations let the unchanged concrete writer's successful encoder law be used inside the original Bundle stack; they assert no generic writer or callback success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B : Type}

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

/-- The actual platform lens sequences the original second computation from the actual first returned platform state. -/
theorem platform_bind (work : StateT P ProbComp A) (next : A → StateT P ProbComp B) :
    (platformWorkH (n := n) (source := source) (KemSK := KemSK) (work >>= next)) =
      (platformWorkH work >>= fun value => platformWorkH (next value)) := by
  funext before
  simp only [platformWorkH, nativeWorkH, StateT.run, bind_apply, simulateQ_bind,
    bind_map_left, map_bind, Functor.map_map]


/-- The actual platform lens retains the entire incoming state for a pure original platform computation. -/
theorem platform_pure (value : A) :
    (platformWorkH (n := n) (source := source) (KemSK := KemSK) (pure value : StateT P ProbComp A)) = pure value := by
  rfl


private noncomputable def platformHom : StateT P ProbComp →ᵐ
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) where
  toFun {_} work := platformWorkH work
  toFun_pure' value := platform_pure value
  toFun_bind' work next := platform_bind work next

/-- Every adaptive original platform program passes through the actual complete-state lens unchanged. -/
theorem platform_simulate {J : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A) :
    platformWorkH (n := n) (source := source) (KemSK := KemSK) (simulateQ implementation work) =
      simulateQ (fun query => platformWorkH (implementation query)) work := by
  simpa only [simulateQ, platformHom] using
    (PFunctor.FreeM.liftM_natural implementation
      (platformHom (n := n) (source := source) (P := P) (KemSK := KemSK)) work)


/-- The actual literal successful reservation and original source encoder remain pure through every actual H platform/local layer. -/
theorem platform_encoder (view : registration.InitView) :
    RegistrationNativePlatformGenericBundle.encoderWith (E := Unit)
      (m := HM (n := n) (source := source) (P := Unit) (KemSK := KemSK))
      (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      (fun query => platformWorkH (RegistrationNativePlatformConcreteSource.writer
        (fun _ => pure (.Ok ())) query)) view =
      pure (.ok (.Some (RegistrationNativeSourceWriterReadback.initVector view))) := by
  unfold RegistrationNativePlatformGenericBundle.encoderWith
  rw [← platform_simulate]
  change StateT.lift (StateT.lift (platformWorkH (n := n) (source := source) (KemSK := KemSK)
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encodeInit view))) = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encode_init, platform_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_encoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_encoder
