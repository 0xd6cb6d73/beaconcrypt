import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInterface

/-! Actual public source slices bound ordinary and test input bytes independently of the adversary's query count. Fresh-message length admission remains a separate source check. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInterface

/-- The byte-size certificate concerns submitted ordinary plaintext and both test alternatives. -/
def InputBound (maximum : Nat) : RegistrationNativeInterface.Query → Prop
  | .inl (.inr (.serverSend _ plaintext)) => plaintext.length ≤ maximum
  | .inl (.inr (.beaconSend _ plaintext)) => plaintext.length ≤ maximum
  | .inr (.test _ left right) => left.length ≤ maximum ∧ right.length ≤ maximum
  | _ => True

/-- Every individual original public command carries genuine source-representable plaintext bytes. -/
theorem nativeQuery_bound (query : FullSpec.Domain) : InputBound Usize.max (nativeQuery query) := by
  rcases query with (coin | command) | secrecy
  · trivial
  · cases command <;> simp only [nativeQuery, nativeCore, nativeCommand, InputBound, TranscriptAuthParts.absSlice, List.length_map]
    all_goals exact Slice.length_ineq _
  · cases secrecy <;> simp only [nativeQuery, nativeSecrecy, InputBound, TranscriptAuthParts.absSlice, List.length_map]
    exact ⟨Slice.length_ineq _, Slice.length_ineq _⟩

/-- The actual public interface embedding preserves this byte certificate on every adaptive reply branch. -/
theorem compile_inputs_bounded {Value : Type} (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (ModeSpec mode) Value) :
    (compile mode work).AllQueriesSatisfy (InputBound Usize.max) := by
  unfold compile
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
      simp only [simulateQ_query_bind, modeAdapter]
      exact ⟨nativeQuery_bound query, ih⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets.nativeQuery_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets.nativeQuery_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded
