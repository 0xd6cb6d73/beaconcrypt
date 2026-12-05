-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology
/-! Full token-content provenance and fresh successful-session ordinals preserve historical authentication receipts after one-use token consumption. No equality of distinct root bytes or DH inputs is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (State Receipt)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame (Extension)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

structure Covered (history : State) (slots : List (Option peer.ConsumedRegistration)) : Prop where
  live : ∀ handle token, slots[handle]? = some (some token) →
    ∃ receipt, history.tokens handle = some receipt ∧ receipt.registration = token
  bounded : ∀ handle receipt, history.tokens handle = some receipt → handle < slots.length

noncomputable def advance (selected : Option Nat) (packet : Slice U8)
    (tokens : Nat → Option beaconcrypt_public_wrapper.server.RegistrationOutput) (before : State) : State :=
  match selected with
  | none => before
  | some handle => match tokens handle with
    | none => before
    | some token => { before with tokens := (Function.update before.tokens handle
        (some ⟨before.position, packet, token.registration⟩)) }

omit material platform ed in
private theorem unchanged (before after : List (Option peer.ConsumedRegistration)) (history : State)
    (extension : Extension before after none) (covered : Covered history before) : Covered history after := by
  constructor
  · intro handle token found
    rcases extension.inherited handle token found with prior | impossible
    · exact covered.live handle token prior
    · cases impossible
  · intro handle receipt found
    exact Nat.lt_of_lt_of_le (covered.bounded handle receipt found) extension.length_le

omit material platform ed in
/-- The exact native extension and maintained full source-token projection preserve live-token coverage and every historical authentication receipt. -/
theorem advance_covered (before after : List (Option peer.ConsumedRegistration)) (history : State)
    (selected : Option Nat) (packet : Slice U8)
    (tokens : Nat → Option beaconcrypt_public_wrapper.server.RegistrationOutput)
    (projection : ∀ handle, (tokens handle).map (fun token => token.registration) = (after[handle]?).join)
    (extension : Extension before after selected) (covered : Covered history before) :
    Covered (advance selected packet tokens history) after := by
  cases selected with
  | none => exact unchanged before after history extension covered
  | some chosen =>
    have fresh := extension.fresh chosen rfl
    cases tokenAt : tokens chosen with
    | none =>
      constructor
      · intro handle token found
        rcases extension.inherited handle token found with prior | introduced
        · simpa only [advance, tokenAt] using covered.live handle token prior
        · have same : chosen = handle := Option.some.inj introduced
          subst handle
          have actual := projection chosen
          simp only [tokenAt, Option.map_none, found, Option.join_some] at actual
          cases actual
      · intro handle receipt found
        exact Nat.lt_of_lt_of_le (covered.bounded handle receipt (by simpa only [advance, tokenAt] using found)) extension.length_le
    | some actual =>
      constructor
      · intro handle token found
        by_cases same : handle = chosen
        · subst handle
          have actualProjection := projection chosen
          simp only [tokenAt, Option.map_some, found, Option.join_some] at actualProjection
          refine ⟨⟨history.position, packet, actual.registration⟩, ?_, Option.some.inj actualProjection⟩
          simp [advance, tokenAt]
        · rcases extension.inherited handle token found with prior | introduced
          · obtain ⟨receipt, recorded, equal⟩ := covered.live handle token prior
            refine ⟨receipt, ?_, equal⟩
            simpa only [advance, tokenAt, Function.update_of_ne same] using recorded
          · exact (same (Option.some.inj introduced).symm).elim
      · intro handle receipt found
        by_cases same : handle = chosen
        · subst handle; omega
        · have recorded : history.tokens handle = some receipt := by
            simpa only [advance, tokenAt, Function.update_of_ne same] using found
          exact Nat.lt_of_lt_of_le (covered.bounded handle receipt recorded) extension.length_le

omit material platform ed in
/-- A newly accepted fresh ordinal cannot overwrite any earlier receipt, including a token already consumed by Build. -/
theorem advance_retained (before after : List (Option peer.ConsumedRegistration)) (history : State)
    (selected : Option Nat) (packet : Slice U8)
    (tokens : Nat → Option beaconcrypt_public_wrapper.server.RegistrationOutput)
    (extension : Extension before after selected) (covered : Covered history before)
    (handle : Nat) (receipt : Receipt) (recorded : history.tokens handle = some receipt) :
    (advance selected packet tokens history).tokens handle = some receipt := by
  cases selected with
  | none => exact recorded
  | some chosen =>
    have fresh := extension.fresh chosen rfl
    have below := covered.bounded handle receipt recorded
    have different : handle ≠ chosen := by omega
    cases tokenAt : tokens chosen with
    | none => simpa only [advance, tokenAt] using recorded
    | some actual => simpa only [advance, tokenAt, Function.update_of_ne different] using recorded


omit material platform ed in
/-- The cold empty token table starts with no historical authentication receipts. -/
theorem empty_covered : Covered RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty [] := by
  constructor
  · intro handle token impossible
    simp at impossible
  · intro handle receipt impossible
    cases impossible

omit material platform ed in
/-- Opening a real source callback advances its ordinal without changing any earlier receipt or live-token coverage. -/
theorem opened_covered (history : State) (slots : List (Option peer.ConsumedRegistration))
    (covered : Covered history slots) : Covered { history with position := history.position + 1 } slots :=
  ⟨covered.live, covered.bounded⟩

/-- Actual source closings preserve live-token authentication coverage, using their exact native callback extension and current maintained token contents. -/
theorem close_covered (before after : List (Option peer.ConsumedRegistration)) (history : State)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    {R : Type} (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (projection : ∀ handle, (objects.tokens handle).map (fun token => token.registration) = (after[handle]?).join)
    (extension : Extension before after
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.lowIntroduced query reply))
    (covered : Covered history before) :
    Covered (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close query (.ok (reply, objects)) history) after := by
  cases query with
  | inr refused => cases refused <;> exact unchanged before after history extension covered
  | inl query => cases query with
    | inl coin => exact unchanged before after history extension covered
    | inr command =>
      cases command
      case accept packet =>
        cases reply with
        | none => exact unchanged before after history extension covered
        | some handle =>
          exact advance_covered before after history (some handle) packet objects.tokens projection extension covered
      all_goals exact unchanged before after history extension covered


/-- Every actual closing retains all earlier authentication receipts, even when its Build consumes the source token. -/
theorem close_retained (before after : List (Option peer.ConsumedRegistration)) (history : State)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    {R : Type} (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (extension : Extension before after
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.lowIntroduced query reply))
    (covered : Covered history before) (handle : Nat) (receipt : Receipt)
    (recorded : history.tokens handle = some receipt) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close query (.ok (reply, objects)) history).tokens handle = some receipt := by
  cases query with
  | inr refused => cases refused <;> exact recorded
  | inl query => cases query with
    | inl coin => exact recorded
    | inr command =>
      cases command
      case accept packet =>
        cases reply with
        | none => exact recorded
        | some chosen => exact advance_retained before after history (some chosen) packet objects.tokens extension covered handle receipt recorded
      all_goals exact recorded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.advance_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.advance_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.advance_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.advance_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.empty_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.empty_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.opened_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.opened_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.close_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.close_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.close_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyCoverage.close_retained
