-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow
/-! Private read receipts retain the actual source-callback ordinal independently of the outer API timestamp. A rejected initial-payload challenge can advance the latter without any source callback. Erasing only these receipts preserves the complete existing live-disclosure execution, its source log, private initial trace and Rust stopping behavior. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note)
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run)
open RegistrationNativePlatformSdkReification (Backend)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P EventP A Q : Type} {source : RegistrationNativeMldsa.Source} {spec : OracleSpec Q}

structure Receipt (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  apiPosition : Nat
  sourceOrdinal : Nat
  request : Request
  reply : Option (Secret source KemSK)

abbrev Platform (source : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  (P × History source KemSK) × List (Receipt source KemSK)

noncomputable def receipt
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (request : Request) (reply : Option (Secret source KemSK)) (before : P × History source KemSK) : Receipt source KemSK :=
  ⟨before.2.position,
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan (sourceLog before.1)).position,
    request, reply⟩

noncomputable def operation (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (request : Request) : M n KemSK R (Platform source KemSK P) (Option (Secret source KemSK)) :=
  fun objects => ⟨fun before =>
    let reply := RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request objects
    pure (.ok (reply, objects), before.1, (before.2.1.1, note request reply before.2.1.2),
      before.2.2 ++ [receipt sourceLog request reply before.2.1])⟩

/-- The read returns only the selected actual field; its private receipt uses the genuine source prefix at that same instant. -/
theorem operation_run (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (request : Request) (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK P)) :
    run (operation view views sourceLog request) before =
      let reply := RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)
      pure (.ok (reply, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before), before.backend.1,
        (before.backend.2.1.1, note request reply before.backend.2.1.2),
        before.backend.2.2 ++ [receipt sourceLog request reply before.backend.2.1]) := rfl

/-- Removing only private ordinal receipts preserves the same current-field reply, complete API history, source objects and physical state. -/
theorem operation_erase (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (request : Request) (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (operation view views sourceLog request) before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosure.operation view views request)
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  rw [operation_run, map_pure, RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step]
  rfl

noncomputable def interpreter (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (sourceImpl : QueryImpl spec (M n KemSK R P)) :
    QueryImpl (spec + RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK)
      (M n KemSK R (Platform source KemSK P))
  | .inl query => RegistrationNativePlatformPublicAdapterTraceLift.lift
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.ordinary sourceImpl query)
  | .inr request => operation view views sourceLog request

/-- The combined query retains the old interface exactly; ordinal receipts never become additional read capabilities. -/
theorem query_erase (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (sourceImpl : QueryImpl spec (M n KemSK R P))
    (query : (spec + RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (interpreter view views sourceLog sourceImpl query) before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter view views sourceImpl query)
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  cases query with
  | inl query => exact RegistrationNativePlatformPublicAdapterTraceLift.lift_erase _ before
  | inr request => exact operation_erase view views sourceLog request before

/-- Erasing only the private exact-clock receipts recovers every adaptive original or initial-payload/live-read continuation, including terminal failure and divergence. -/
theorem program_erase (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (sourceLog : P → RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R EventP)
    (sourceImpl : QueryImpl spec (M n KemSK R P))
    (work : OracleComp (spec + RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform source KemSK P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (simulateQ (interpreter view views sourceLog sourceImpl) work) before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter view views sourceImpl) work)
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.program (interpreter view views sourceLog sourceImpl)
    (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter view views sourceImpl)
    (query_erase view views sourceLog sourceImpl) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.operation_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.operation_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.operation_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.operation_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.query_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.program_erase
