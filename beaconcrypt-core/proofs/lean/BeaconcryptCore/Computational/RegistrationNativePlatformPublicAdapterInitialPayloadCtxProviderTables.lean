-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider
import BeaconcryptCore.Computational.RegistrationNativeG3Tables
import VCVio.EvalDist.Monad.UniformTable
/-! The existing uniform material44 table separates into independent key32 and nonce12 tables. A selected key cell can be drawn by the one-key challenger before the remaining material, through every continuation. The executable stage compiler ignores the corresponding known-key table cell, so replacing that cell by a public constant does not change its program. This sampling law supplies neither source nonce freshness nor the global origin/alias event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider (route compile client)
open LazyOracleDiscard (LawEq)
variable {n : Nat} {P E A : Type}
abbrev KeyTable (n : Nat) := PqxdhRecordLiftInterface.Slot n → CtxKey
abbrev NonceTable (n : Nat) := PqxdhRecordLiftInterface.Slot n → CtxNonce

def join (keys : KeyTable n) (nonces : NonceTable n) : RegistrationNativeG3Tables.MaterialTable n :=
  fun slot => (keys slot, nonces slot)

def tableEquiv : KeyTable n × NonceTable n ≃ RegistrationNativeG3Tables.MaterialTable n where
  toFun tables := join tables.1 tables.2
  invFun table := ((fun slot => (table slot).1), fun slot => (table slot).2)
  left_inv _tables := rfl
  right_inv _table := rfl

/-- Actual uniform material44 table draws are independent key32 and nonce12 tables under every continuation, including failed source startup. -/
theorem uniform_tables {Result : Type} (next : RegistrationNativeG3Tables.MaterialTable n → ProbComp Result) :
    LawEq ($ᵗ RegistrationNativeG3Tables.MaterialTable n >>= next)
      (do let keys ← $ᵗ KeyTable n; let nonces ← $ᵗ NonceTable n; next (join keys nonces)) := by
  intro β _ continuation
  let : MeasurableSpace (KeyTable n × NonceTable n) := ⊤
  let : DiscreteMeasurableSpace (KeyTable n × NonceTable n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let : MeasurableSpace (RegistrationNativeG3Tables.MaterialTable n) := ⊤
  let : DiscreteMeasurableSpace (RegistrationNativeG3Tables.MaterialTable n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have pair : (($ᵗ (KeyTable n × NonceTable n)) >>= fun tables => next (tableEquiv tables) >>= continuation) =
      ((do let keys ← $ᵗ KeyTable n; let nonces ← $ᵗ NonceTable n; next (join keys nonces)) >>= continuation) := by
    rw [← PqxdhFullSecretInputKdf.pairSample (A := KeyTable n) (B := NonceTable n)]
    simp only [bind_assoc, pure_bind]
    rfl
  rw [← pair, bind_assoc]
  exact (evalDist_bind_bijective_uniform_cross _ _ SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample tableEquiv tableEquiv.bijective (fun table => next table >>= continuation)).symm

/-- The selected material key is one independent uniform draw; the same complete table is restored by overwriting its selected cell. -/
theorem selected_key (selected : PqxdhRecordLiftInterface.Slot n) {Result : Type}
    (next : RegistrationNativeG3Tables.MaterialTable n → ProbComp Result) :
    LawEq ($ᵗ RegistrationNativeG3Tables.MaterialTable n >>= next)
      (do let key ← $ᵗ CtxKey; let keys ← $ᵗ KeyTable n; let nonces ← $ᵗ NonceTable n
          next (join (Function.update keys selected key) nonces)) := by
  have split := uniform_tables next
  intro β _ continuation
  rw [split β continuation]
  let : MeasurableSpace CtxKey := ⊤
  let : DiscreteMeasurableSpace CtxKey := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  simpa only [bind_assoc] using
    (evalDist_bind_bind_update ($ᵗ CtxKey) ($ᵗ KeyTable n)
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample selected
      (fun keys => ($ᵗ NonceTable n >>= fun nonces => next (join keys nonces)) >>= continuation)).symm

/-- Neither the selected route nor any other route reads the selected reference's known-key table cell. -/
theorem route_erases_selected (selected reference : Nat) (knownKeys : Nat → CtxKey) (dummy : CtxKey) :
    route selected reference (Function.update knownKeys selected dummy) = route selected reference knownKeys := by
  funext query
  cases query with
  | inl request =>
    by_cases same : reference = selected
    · simp only [route, ite_eq_left same]
    · simp only [route, ite_eq_right same]
      rw [Function.update_of_ne same]
  | inr known => rfl

/-- The complete executable stage dictionary ignores selected key bytes in its auxiliary known table. -/
theorem compile_erases_selected (selected : Nat) (knownKeys : Nat → CtxKey) (dummy : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8)))) :
    compile selected (Function.update knownKeys selected dummy) allocation writer = compile selected knownKeys allocation writer := by
  funext query
  cases query with
  | inl command =>
    cases command <;> simp only [compile, route_erases_selected]
  | inr request => rfl

/-- All future adaptive commands preserve the same selected-key erasure, including known calls chosen after earlier answers. -/
theorem client_erases_selected (selected : Nat) (knownKeys : Nat → CtxKey) (dummy : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.Spec A) (before : P) :
    client selected (Function.update knownKeys selected dummy) allocation writer work before =
      client selected knownKeys allocation writer work before := by
  simp only [client, compile_erases_selected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.uniform_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.uniform_tables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.selected_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.selected_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.route_erases_selected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.route_erases_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.compile_erases_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.compile_erases_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.client_erases_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.client_erases_selected
