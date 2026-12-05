-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
/-! The stopped selected-world client retains every read before emission, including the unavailable selected-material read. Its executable history stores an opaque material marker rather than the challenger key. Successful history emission needs no key; mathematical interpretation recovers the exact source receipt at the separately maintained public API and actual source-prefix clocks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

inductive Answer (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  | known (value : Secret source KemSK)
  | record (value : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.Value)

structure Entry (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  apiPosition : Nat
  sourceOrdinal : Nat
  request : Request
  answer : Option (Answer source KemSK)

def interpret (key : RootOutput) : Option (Answer source KemSK) → Option (Secret source KemSK)
  | none => none
  | some (.known value) => some value
  | some (.record value) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.interpret key (some value)

def emit : Option (Answer source KemSK) → Option (Option (Secret source KemSK))
  | none => some none
  | some (.known value) => some (some value)
  | some (.record value) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.emit (some value)

def receipt (key : RootOutput) (entry : Entry source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK :=
  ⟨entry.apiPosition, entry.sourceOrdinal, entry.request, interpret key entry.answer⟩

def receipts (key : RootOutput) (history : List (Entry source KemSK)) :
    List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK) := history.map (receipt key)

def emitReceipt (entry : Entry source KemSK) :
    Option (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK) :=
  (emit entry.answer).map fun value => ⟨entry.apiPosition, entry.sourceOrdinal, entry.request, value⟩

/-- A successful read emits the complete actual optional source value without receiving the selected key. -/
theorem emit_exact (key : RootOutput) (answer : Option (Answer source KemSK)) (actual : Option (Secret source KemSK))
    (emitted : emit answer = some actual) : interpret key answer = actual := by
  cases answer with
  | none => exact Option.some.inj emitted
  | some answer => cases answer with
    | known value => exact Option.some.inj emitted
    | record value => exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.emit_exact key (some value) actual emitted

/-- A hidden selected material marker is the sole unavailable read; missing fields and known full material remain ordinary source replies. -/
theorem stopped_iff (answer : Option (Answer source KemSK)) :
    emit answer = none ↔ ∃ nonce, answer = some (.record (.material (.hidden nonce))) := by
  cases answer with
  | none => simp [emit]
  | some answer => cases answer with
    | known value => simp [emit]
    | record value =>
      simp only [emit, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.stopped_iff,
        Option.some.injEq, Answer.record.injEq]

/-- Successful private receipt emission preserves the exact actual source clock, API clock and read request as well as the returned value. -/
theorem receipt_exact (key : RootOutput) (entry : Entry source KemSK)
    (actual : RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)
    (emitted : emitReceipt entry = some actual) : receipt key entry = actual := by
  unfold emitReceipt at emitted
  cases found : emit entry.answer with
  | none => simp only [found, Option.map_none] at emitted; cases emitted
  | some value =>
    simp only [found, Option.map_some, Option.some.injEq] at emitted
    rw [← emitted]
    exact congrArg (fun value =>
      (⟨entry.apiPosition, entry.sourceOrdinal, entry.request, value⟩ :
        RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
      (emit_exact key entry.answer value found)

def emitHistory : List (Entry source KemSK) →
    Option (List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
  | [] => some []
  | entry :: history => match emitReceipt entry, emitHistory history with
      | some actual, some remaining => some (actual :: remaining)
      | _, _ => none

/-- The executable successful read tape is the literal full actual source receipt history for every selected-key interpretation, without supplying that key to the history emitter. -/
theorem history_exact (key : RootOutput) (history : List (Entry source KemSK))
    (actual : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
    (emitted : emitHistory history = some actual) : receipts key history = actual := by
  induction history generalizing actual with
  | nil => exact Option.some.inj emitted
  | cons entry history ih =>
    cases first : emitReceipt entry with
    | none => simp only [emitHistory, first] at emitted; cases emitted
    | some head =>
      cases remaining : emitHistory history with
      | none => simp only [emitHistory, first, remaining] at emitted; cases emitted
      | some tail =>
        simp only [emitHistory, first, remaining, Option.some.injEq] at emitted
        rw [← emitted]
        simp only [receipts, List.map_cons]
        rw [receipt_exact key entry head first]
        exact congrArg (List.cons head) (ih tail remaining)


variable {I : Type} {spec : OracleSpec I}

/-- Record the actual symbolic read first; the outer option is evaluated only after its private receipt has been appended. -/
def operation (entry : Entry source KemSK) :
    StateT (List (Entry source KemSK)) (OracleComp spec) (Option (Option (Secret source KemSK))) := fun history =>
  pure (emit entry.answer, history ++ [entry])

/-- The complete read computation makes no component query and keeps the exact receipt even on selected-material stopping. -/
theorem operation_run (entry : Entry source KemSK) (history : List (Entry source KemSK)) :
    (operation (spec := spec) entry).run history = pure (emit entry.answer, history ++ [entry]) := rfl

/-- Mathematical source receipt projection retains every earlier read and the precise final unavailable read at its original clocks. -/
theorem receipts_append (key : RootOutput) (entry : Entry source KemSK) (history : List (Entry source KemSK)) :
    receipts key (history ++ [entry]) = receipts key history ++ [receipt key entry] := by
  simp only [receipts, List.map_append, List.map_cons, List.map_nil]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.stopped_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.stopped_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.receipt_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.receipt_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.history_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.history_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.operation_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.operation_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.receipts_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.receipts_append
