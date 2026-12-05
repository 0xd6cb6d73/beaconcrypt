-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
/-! The complete symbolic record-read tape stores each original request with its separate API and source clocks before attempting emission. A hidden chain is a marker, not a retained copy of the input; stopping keeps the attempted read in private history. Mathematical interpretation alone restores the actual disclosed chain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads (Value interpret emit emit_exact)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

structure Entry where
  apiPosition : Nat
  sourceOrdinal : Nat
  request : Request
  answer : Option Value

def receipt (target : RatchetChain) (entry : Entry) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK :=
  ⟨entry.apiPosition, entry.sourceOrdinal, entry.request, interpret target entry.answer⟩

def receipts (target : RatchetChain) (history : List Entry) :
    List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK) := history.map (receipt target)

def emitReceipt (entry : Entry) :
    Option (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK) :=
  (emit entry.answer).map fun value => ⟨entry.apiPosition, entry.sourceOrdinal, entry.request, value⟩

/-- A successful complete receipt preserves the exact original source request, both clocks and actual optional read reply without receiving the hidden chain. -/
theorem receipt_exact (target : RatchetChain) (entry : Entry)
    (actual : RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)
    (emitted : emitReceipt entry = some actual) : receipt target entry = actual := by
  unfold emitReceipt at emitted
  cases found : emit (source := source) (KemSK := KemSK) entry.answer with
  | none => simp only [found, Option.map_none] at emitted; cases emitted
  | some value =>
    simp only [found, Option.map_some, Option.some.injEq] at emitted
    rw [← emitted]
    exact congrArg (fun value =>
      (⟨entry.apiPosition, entry.sourceOrdinal, entry.request, value⟩ :
        RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
      (emit_exact target entry.answer value found)

def emitHistory : List Entry →
    Option (List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
  | [] => some []
  | entry :: history => match emitReceipt entry, emitHistory history with
      | some actual, some remaining => some (actual :: remaining)
      | _, _ => none

/-- Every successfully emitted history is the complete actual source receipt tape, including repeated and failed optional reads at their original positions. -/
theorem history_exact (target : RatchetChain) (history : List Entry)
    (actual : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
    (emitted : emitHistory history = some actual) : receipts target history = actual := by
  induction history generalizing actual with
  | nil => exact Option.some.inj emitted
  | cons entry history ih =>
    cases first : emitReceipt (source := source) (KemSK := KemSK) entry with
    | none => simp only [emitHistory, first] at emitted; cases emitted
    | some head =>
      cases remaining : emitHistory (source := source) (KemSK := KemSK) history with
      | none => simp only [emitHistory, first, remaining] at emitted; cases emitted
      | some tail =>
        simp only [emitHistory, first, remaining, Option.some.injEq] at emitted
        rw [← emitted]
        simp only [receipts, List.map_cons]
        rw [receipt_exact target entry head first]
        exact congrArg (List.cons head) (ih tail remaining)

variable {I : Type} {spec : OracleSpec I}

def operation (entry : Entry) : StateT (List Entry) (OracleComp spec) (Option (Option (Secret source KemSK))) :=
  fun history => pure (emit entry.answer, history ++ [entry])

/-- The actual attempted read is appended before emission, and remains appended when the unavailable chain stops the continuation; no component or coin query is made. -/
theorem operation_run (entry : Entry) (history : List Entry) :
    (operation (source := source) (KemSK := KemSK) (spec := spec) entry).run history =
      pure (emit entry.answer, history ++ [entry]) := rfl

/-- Source projection keeps the precise stopped read after every earlier receipt, rather than dropping it or changing either clock. -/
theorem receipts_append (target : RatchetChain) (entry : Entry) (history : List Entry) :
    receipts (source := source) (KemSK := KemSK) target (history ++ [entry]) =
      receipts target history ++ [receipt target entry] := by
  simp only [receipts, List.map_append, List.map_cons, List.map_nil]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.receipt_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.receipt_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.history_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.history_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.operation_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.operation_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.receipts_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReadHistory.receipts_append
