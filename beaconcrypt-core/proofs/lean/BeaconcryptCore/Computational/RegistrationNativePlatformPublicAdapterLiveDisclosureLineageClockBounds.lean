-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication
/-! Every source-origin callback stored by the literal private lineage fold belongs to its current source prefix. This pure chronological fact permits retention of the exact Build opening/authentication occurrence without reconstructing a session from equal root bytes. Source tape and private birth values are never exposed by a live read. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (State Origin empty stage close step scan)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

def Bounded (before : State) : Prop :=
  (∀ origin, before.pending = some origin → origin.callback ≤ before.position) ∧
    ∀ owner origin, before.roots owner = some origin → origin.callback ≤ before.position

omit material platform ed in
private theorem empty_bounded : Bounded empty := by
  constructor
  · intro origin impossible; cases impossible
  · intro owner origin impossible; cases impossible

omit material platform ed in
private theorem install_bounded (before : State) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (origin : Origin) (prior : Bounded before) (reached : before.pending = some origin) :
    Bounded {before with pending := none, roots := Function.update before.roots owner (some origin)} := by
  constructor
  · intro origin impossible; cases impossible
  · intro other actual found
    dsimp only at found ⊢
    by_cases same : other = owner
    · subst other
      rw [Function.update_self, Option.some.injEq] at found
      subst actual
      exact prior.1 origin reached
    · rw [Function.update_of_ne same] at found
      exact prior.2 other actual found

private theorem closed_bounded (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) (prior : Bounded before) : Bounded (close query reply before) := by
  unfold close
  split
  · split
    · apply install_bounded before _ _ prior
      assumption
    · exact ⟨(by intro origin impossible; cases impossible), prior.2⟩
  · split
    · apply install_bounded before _ _ prior
      assumption
    · exact ⟨(by intro origin impossible; cases impossible), prior.2⟩
  · exact ⟨(by intro origin impossible; cases impossible), prior.2⟩

private theorem step_bounded (event : Event n KemSK R P) (before : State) (prior : Bounded before) :
    Bounded (step event before) := by
  cases event with
  | opened query stored =>
    constructor
    · intro origin impossible; cases impossible
    · intro owner origin found
      change origin.callback ≤ before.position + 1
      exact le_trans (prior.2 owner origin found) (by omega)
  | stage actual =>
    simp only [step, stage]
    split
    · exact prior
    · constructor
      · intro origin same
        exact le_of_eq (congrArg Origin.callback (Option.some.inj same)).symm
      · exact prior.2
  | closed query reply backend => exact closed_bounded query reply before prior

/-- The literal source fold places every pending or installed birth at an ordinal in its actual completed/opened prefix, for arbitrary failures and later stages. -/
theorem bounded (events : Log n KemSK R P) (before : State) (prior : Bounded before) :
    Bounded (scan events before) := by
  induction events generalizing before with
  | nil => exact prior
  | cons event rest ih => exact ih (step event before) (step_bounded event before prior)

/-- Every currently recorded source stream refers to an actual earlier source callback, independent of root aliases or replacement at another peer. -/
theorem recorded (events : Log n KemSK R P) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (origin : Origin) (selected : (scan events empty).roots owner = some origin) :
    origin.callback ≤ (scan events empty).position :=
  (bounded events empty empty_bounded).2 owner origin selected

/-- The old origin's actual ordinal is within the same Auth/Build-opening prefix, so an arbitrary future source schedule retains its captured authentication occurrence. -/
theorem captured_before (events : Log n KemSK R P) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (origin : Origin) (selected : (scan events empty).roots owner = some origin) :
    origin.callback ≤ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan events).authentication.position := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_authentication]
  change origin.callback ≤ (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan events
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).position
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.source_clock events
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty empty rfl]
  exact recorded events owner origin selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.captured_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.captured_before
