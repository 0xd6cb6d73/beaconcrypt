-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBundleNeutral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedDispatcher
/-! Each actual current source operation preserves earlier classical capture while adding only internal Stage observations. Its folded dispatcher retains the exact source outcome and physical state, with callback boundary disclosure derived from that same execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error S A :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

open RegistrationNativePlatformPublicAdapterSourceEvents (Spec State Outcome)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run)
open RegistrationNativePlatformPublicAdapterArchivalCapture (capture Archive)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))

theorem stages_preserved (selected : Spec.Domain)
    (before : State n KemSK R P) (result : Outcome n KemSK R P (Spec.Range selected))
    (supported : result ∈ support (run
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages configuration created selected) before)) :
    capture configuration.view result.2.2.2 = capture configuration.view before.backend.2.2 := by
  cases selected with
  | inr refused => exact RegistrationNativePlatformPublicAdapterArchivalSourceFold.lift_preserved configuration.view _ before result supported
  | inl selected => cases selected with
    | inl coin => exact RegistrationNativePlatformPublicAdapterArchivalSourceFold.lift_preserved configuration.view _ before result supported
    | inr command => cases command with
      | bundle index =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
          RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at supported
        exact RegistrationNativePlatformPublicAdapterArchivalBundleNeutral.operation_preserved configuration created before index result supported
      | build handle payload =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
          RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
          ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration before handle payload] at supported
        exact RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.operation_preserved setup configuration before handle payload result supported
      | finish index input =>
        rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
          RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at supported
        exact RegistrationNativePlatformPublicAdapterArchivalFinishPhysical.operation_preserved configuration created before index input result supported
      | _ => exact RegistrationNativePlatformPublicAdapterArchivalSourceFold.lift_preserved configuration.view _ before result supported

noncomputable def interpreter : QueryImpl Spec
    (RegistrationNativePlatformPublicAdapterSourceRuntime.M n KemSK R (P × Archive)) := fun selected =>
  RegistrationNativePlatformPublicAdapterArchivalSourceFold.query configuration.view selected
    (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created selected)

/-- The folded actual callback contains exactly the same source result and terminal primitive/platform state, plus its reached classical history. -/
theorem query (selected : Spec.Domain) (before : State n KemSK R P) :
    RegistrationNativePlatformPublicAdapterArchivalSourceFold.outcome configuration.view <$>
      run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created selected) before =
    run (interpreter configuration created selected)
      (RegistrationNativePlatformPublicAdapterArchivalSourceFold.store configuration.view before) := by
  have erased := RegistrationNativePlatformPublicAdapterLoggedDispatcher.query_erase configuration created selected before
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at erased
  rw [interpreter, RegistrationNativePlatformPublicAdapterArchivalSourceFold.run_query,
    RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback]
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceFold.callback configuration.view selected
    (fun current => run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages configuration created selected) current)
    (stages_preserved configuration created selected) before]
  rw [erased]
  rfl

/-- Arbitrary adaptive current source clients preserve the full chronological classical capture jointly with their exact Rust result and physical terminal state. -/
theorem program {Value : Type} (work : OracleComp Spec Value) (before : State n KemSK R P) :
    RegistrationNativePlatformPublicAdapterArchivalSourceFold.outcome configuration.view <$>
      run (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work) before =
    run (simulateQ (interpreter configuration created) work)
      (RegistrationNativePlatformPublicAdapterArchivalSourceFold.store configuration.view before) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceFold.program configuration.view _ _
    (query configuration created) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher.stages_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher.stages_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher.program
