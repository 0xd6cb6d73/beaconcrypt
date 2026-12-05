-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
/-! Opening and closing one actual source callback transports a locally proved root-receipt invariant to its complete chronological event tape. Opening changes no source object or previous root; closing observes that same supported source outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan close)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (origins RecordedObjects)
open RegistrationNativePlatformPublicAdapterSourceEvents (Spec)
open RegistrationNativePlatformSdkReification (Backend)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P

private theorem roots_congr (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (views : AdapterPublicWrapperStorage.Views) (before after : Shadow) (objects : Objects)
    (same : before.roots = after.roots) (invariant : RecordedObjects source views before objects) :
    RecordedObjects source views after objects := by
  constructor
  · intro owner kernel selected
    obtain ⟨origin, recorded⟩ := invariant.1 owner kernel selected
    exact ⟨origin, (congrFun same owner).symm.trans recorded⟩
  · have pairs : origins source after = origins source before := by
      funext owner
      simp only [origins, ← same]
    rw [pairs]
    exact invariant.2

/-- Local supported-operation preservation composes with the literal chronological callback markers, including the actual returned source objects and backend. -/
theorem callback (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (views : AdapterPublicWrapperStorage.Views)
    (query : Spec.Domain)
    (operation : State → ProbComp (RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Spec.Range query)))
    (before : State) (reply : Spec.Range query) (objects : Objects) (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (keeps : ∀ (first : State) (answer : Spec.Range query) (actualObjects : Objects) (next : Backend n KemSK × (P × Log)),
      (.ok (answer, actualObjects), next) ∈ support (operation first) →
      RecordedObjects source views (scan first.backend.2.2 seed) (RegistrationNativePlatformPublicAdapterSourceRuntime.objects first) →
      RecordedObjects source views (close query (.ok (answer, actualObjects)) (scan next.2.2 seed)) actualObjects)
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterSourceEvents.callback query operation before))
    (prior : RecordedObjects source views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects source views (scan backend.2.2 seed) objects := by
  let opened := RegistrationNativePlatformPublicAdapterSourceEvents.append before
    (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
  have rootEq : (scan before.backend.2.2 seed).roots = (scan opened.backend.2.2 seed).roots := by
    change (scan before.backend.2.2 seed).roots =
      (scan (before.backend.2.2 ++ [.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before)]) seed).roots
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
    rfl
  have openedPrior : RecordedObjects source views (scan opened.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects opened) :=
    roots_congr source views _ _ _ rootEq prior
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (reply, objects) := congrArg Prod.fst same
  have eventsEq := congrArg (fun result => result.2.2.2) same
  rw [wordEq] at called eventsEq
  have kept := keeps opened reply objects currentBackend called openedPrior
  rw [← eventsEq, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan_append]
  exact kept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback.callback
