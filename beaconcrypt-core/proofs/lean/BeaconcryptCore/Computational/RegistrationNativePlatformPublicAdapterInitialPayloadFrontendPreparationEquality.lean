-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash
/-! Changing only an equal-length private application preserves preparation after executing the concrete source transcript hash. An admitted descriptor retains the same control, binding, candidate, source message and frontend state; its application field alone changes. Refusals remain the same original results. The public hash effects and reached state remain exact; the other frontend leaves stay open for their source compiler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality
open RegistrationNativePlatformServerFrontendProgram (Spec reserve)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore (Prepared)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput (lookupApplication initialApplication)
open RegistrationServerMaterialFrontend (State token)
open RegistrationServerReferenceRoot (Ready)
open RegistrationPublicationKernelErasure (mapOk)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash (normalize)
variable {n : Nat} {P : Type}

def application (right : Slice U8) : Prepared → Prepared
  | .finished reply before => .finished reply before
  | .demand control initial message before => .demand control (initialApplication right initial) message before

/-- Exact reservation/refusal behavior depends on the successful public initial fields, with only application replaced. -/
theorem afterResult (control : pqxdh.ServerState) (message : RegistrationNativeRelatedFamily.Message)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState))
    (right : Slice U8) (before : State) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message
        (mapOk (initialApplication right) <$> action) before =
      application right <$> RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message action before := by
  cases action with
  | fail error => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_pure, application]; rfl
  | div => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_pure, application]; rfl
  | ok result => cases result with
    | Err previous => simp only [RawCtxMaterialInterpretation.rust_map_ok, mapOk,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_pure, application]
    | Ok initial =>
      simp only [RawCtxMaterialInterpretation.rust_map_ok, mapOk,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult, map_bind]
      apply bind_congr
      intro admitted
      cases admitted <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_pure, application]

/-- Actual occupancy runs the concrete owned hash operation before the same reservation and application-adjusted descriptor. -/
theorem afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (right : Slice U8)
    (same : lookup.application.val.length = right.val.length) (occupied : Bool) (before : State) :
    simulateQ (normalize (n := n) (P := P))
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control
          (lookupApplication right lookup) message occupied before) =
      application right <$>
        simulateQ normalize
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control lookup message occupied before) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash.afterOccupancy control lookup message right same occupied before

private theorem lookup_application (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (registration : peer.ConsumedRegistration) (left : Slice U8) (lookup : peer.CompletionLookup)
    (began : peer.begin_completion_lookup control pin registration left = .ok (.Ok lookup)) : lookup.application = left := by
  obtain ⟨next, nextRun⟩ := BeaconcryptCore.PanicFreedom.server_next_key_id_ok control
  cases next with
  | Err error => simp only [peer.begin_completion_lookup, nextRun, bind_tc_ok] at began; cases began
  | Ok keyId =>
    simp only [peer.begin_completion_lookup, nextRun, bind_tc_ok] at began
    cases began
    rfl

/-- Repeated-pin failure, lookup, sizing and occupancy queries are identical for equal-length applications. -/
theorem afterPin (control : pqxdh.ServerState) (ready : Ready) (left right : Slice U8)
    (same : left.val.length = right.val.length)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : State) :
    simulateQ (normalize (n := n) (P := P))
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready right current before) =
      application right <$>
        simulateQ normalize
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready left current before) := by
  cases current with
  | fail error => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, simulateQ_pure, map_pure, application]
  | div => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, simulateQ_pure, map_pure, application]
  | ok answer => cases answer with
    | none => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, simulateQ_pure, map_pure, application]
    | some pin =>
      have relation := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.begin control pin (token ready) left right
      cases began : peer.begin_completion_lookup control pin (token ready) left with
      | fail error =>
        rw [began] at relation
        change peer.begin_completion_lookup control pin (token ready) right = .fail error at relation
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation, simulateQ_pure, map_pure, application]
      | div =>
        rw [began] at relation
        change peer.begin_completion_lookup control pin (token ready) right = .div at relation
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation, simulateQ_pure, map_pure, application]
      | ok answer => cases answer with
        | Err previous =>
          rw [began] at relation
          change peer.begin_completion_lookup control pin (token ready) right = .ok (.Err previous) at relation
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation, simulateQ_pure, map_pure, application]
        | Ok lookup =>
          have appEq := lookup_application control pin (token ready) left lookup began
          rw [began] at relation
          change peer.begin_completion_lookup control pin (token ready) right = .ok (.Ok (lookupApplication right lookup)) at relation
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation,
            RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.request]
          cases requested : lookup.request with
          | fail error => simp only [simulateQ_pure, map_pure, application]
          | div => simp only [simulateQ_pure, map_pure, application]
          | ok keyId =>
            have sizes := (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.preflight left right same keyId).symm
            by_cases fits : RegistrationServerSdkSource.preflight left keyId = true
            · simp only [sizes, ite_eq_left fits, simulateQ_bind, map_bind]
              apply bind_congr
              intro occupied
              exact afterOccupancy control lookup ready.reference right (by simpa only [appEq] using same) occupied before
            · simp only [sizes, ite_eq_right fits, simulateQ_pure, map_pure, application]

/-- The actual repeated pin query and all later preparation leaves agree at equal lengths. -/
theorem complete (ready : Ready) (left right : Slice U8) (same : left.val.length = right.val.length) (before : State) :
    simulateQ (normalize (n := n) (P := P))
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready right before) =
      application right <$> simulateQ normalize
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready left before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete, simulateQ_bind, map_bind]
  apply bind_congr
  intro current
  exact afterPin before.control ready left right same current before

/-- Full literal one-use preparation has the same interpreted result/state and public hash effects; only an admitted descriptor's application changes. -/
theorem prepare (handle : Nat) (left right : Slice U8) (same : left.val.length = right.val.length) (before : State) :
    simulateQ (normalize (n := n) (P := P))
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle (some right) before) =
      application right <$>
        simulateQ normalize
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle (some left) before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare
  cases RegistrationServerMaterialFrontend.take handle before with
  | mk selected current => cases selected with
    | none => simp only [simulateQ_pure, map_pure, application]
    | some ready => exact complete ready left right same current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterResult
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterOccupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterOccupancy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterPin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.complete
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.prepare
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality
