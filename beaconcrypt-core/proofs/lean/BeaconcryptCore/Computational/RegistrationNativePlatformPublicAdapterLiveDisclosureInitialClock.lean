-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
/-! A private pre-dispatch clock freezes the actual source prefix before an admitted initial challenge. The ordinary public unused/equal-nonempty guard is unchanged. This annotation lives below RustT and preserves every actual outcome; it grants no read capability and exposes no source snapshot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Admissible)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P EventP A Q : Type} {source : RegistrationNativeMldsa.Source} {spec : OracleSpec Q}

structure Attempt where
  session : Nat
  left : Slice U8
  right : Slice U8

structure Clock where
  apiPosition : Nat
  sourceOrdinal : Nat
  session : Nat
  length : Nat

variable (privateI : P → Private R)
variable (history : P → RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
variable (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)

noncomputable def next (attempt : Option Attempt) (before : P) (previous : Option Clock) : Option Clock :=
  match attempt with
  | none => previous
  | some selected =>
    if !(privateI before).selected.isSome ∧ Admissible selected.left selected.right then
      some ⟨(history before).position,
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan (sourceLog before)).position,
        selected.session, selected.left.length⟩
    else previous

noncomputable def mark (attempt : Option Attempt) : M n KemSK R (P × Option Clock) Unit :=
  fun objects => ⟨fun before => pure (.ok ((), objects), before.1, before.2.1,
    next privateI history sourceLog attempt before.2.1 before.2.2)⟩

/-- The pre-dispatch annotation freezes only the exact prefix clock and public metadata, before any actual selected source Build. -/
theorem mark_run (attempt : Option Attempt)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P × Option Clock)) :
    run (mark privateI history sourceLog attempt) before = pure
      (.ok ((), RegistrationNativePlatformPublicAdapterSourceRuntime.objects before), before.backend.1, before.backend.2.1,
        next privateI history sourceLog attempt before.backend.2.1 before.backend.2.2) := rfl

noncomputable def interpreter (attempt : spec.Domain → Option Attempt)
    (sourceImpl : QueryImpl spec (M n KemSK R P)) : QueryImpl spec (M n KemSK R (P × Option Clock)) :=
  fun query => mark privateI history sourceLog (attempt query) >>= fun _ =>
    RegistrationNativePlatformPublicAdapterTraceLift.lift (sourceImpl query)

/-- Erasing only the private dispatch clock preserves the exact source query and every terminal physical state. -/
theorem query_erase (attempt : spec.Domain → Option Attempt)
    (sourceImpl : QueryImpl spec (M n KemSK R P)) (query : spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P × Option Clock)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (interpreter privateI history sourceLog attempt sourceImpl query) before =
      run (sourceImpl query) (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  rw [interpreter, RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, mark_run, pure_bind]
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterTraceLift.lift_erase]
  rfl

/-- Arbitrary adaptive continuations retain their exact source behavior when only private dispatch clocks are projected away. -/
theorem program_erase (attempt : spec.Domain → Option Attempt)
    (sourceImpl : QueryImpl spec (M n KemSK R P)) (work : OracleComp spec A)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P × Option Clock)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (simulateQ (interpreter privateI history sourceLog attempt sourceImpl) work) before =
      run (simulateQ sourceImpl work) (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.program (interpreter privateI history sourceLog attempt sourceImpl) sourceImpl
    (query_erase privateI history sourceLog attempt sourceImpl) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.mark_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.mark_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.query_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.program_erase
