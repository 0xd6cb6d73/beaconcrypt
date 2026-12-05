-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand
/-! Each actual symbolic root callback appends precisely the same family coordinate to the query log and the original Word trace. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog
open RegistrationNativeSecretWord (Word)
open PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily (Admitted message)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead WordBase wordTrace)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels coordinate)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
variable {T KemSK : Type}

def emitted (request : agreement.RootKdfRequest) (word : Word) : List PqxdhCorrelatedExtractFamily.Message :=
  if Admitted request then match word with
    | .literal _ => []
    | .atom => [message request]
  else []

/-- Logging the literal or opaque root program adds exactly its source-derived family query, if any. -/
theorem root_log (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (past : List PqxdhCorrelatedExtractFamily.Message) :
    (simulateQ handler (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word)).run past =
      (fun reply => (reply, past ++ emitted request word)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word := by
  by_cases admitted : Admitted request
  · cases word with
    | literal value =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_true, emitted,
        simulateQ_pure, StateT.run_pure, List.append_nil, map_pure]
    | atom =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_true, emitted,
        simulateQ_map, simulateQ_spec_query, StateT.run, Functor.map_map]
      rfl
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, emitted]

/-- Ordinary random coins never alter the family-coordinate chronology. -/
theorem coins_log {Value : Type} (work : ProbComp Value) (past : List PqxdhCorrelatedExtractFamily.Message) :
    (simulateQ handler (PqxdhCorrelatedExpand.rootCoins work)).run past =
      (fun value => (value, past)) <$> PqxdhCorrelatedExpand.rootCoins work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp [PqxdhCorrelatedExpand.rootCoins]
  | query_bind query next ih =>
    simp only [PqxdhCorrelatedExpand.rootCoins, OracleComp.liftComp_bind, simulateQ_bind]
    change ((simulateQ handler (RootSpec.query (.inl query)) >>= fun answer =>
      simulateQ handler (PqxdhCorrelatedExpand.rootCoins (next answer))).run past) = _
    simp only [simulateQ_spec_query, map_bind]
    change (do let value ← (RootSpec.query (.inl query) : OracleComp RootSpec _)
               (simulateQ handler (PqxdhCorrelatedExpand.rootCoins (next value))).run past) =
      (do let value ← (RootSpec.query (.inl query) : OracleComp RootSpec _)
          (fun value => (value, past)) <$> PqxdhCorrelatedExpand.rootCoins (next value))
    exact bind_congr fun value => ih value

/-- The pre-clear Word trace appends the same family coordinate in the same source order. -/
theorem trace_log (before : WordBase (T := T) (KemSK := KemSK)) (request : agreement.RootKdfRequest) (word : Word)
    (reply : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range (.inr (request, word)))
    (past : List (WordRead T KemSK)) :
    labels (wordTrace before (.inr (request, word)) reply past) = labels past ++ emitted request word := by
  by_cases admitted : Admitted request
  · have fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request := admitted.2
    cases word <;> simp [wordTrace, labels, coordinate, emitted, admitted, fixed]
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
    · cases word <;> simp [wordTrace, labels, coordinate, emitted, admitted, fixed]
    · have noAdmission : ¬ Admitted request := admitted
      simp [wordTrace, labels, coordinate, emitted, noAdmission, fixed]

#guard_full_output_values coins_log includes [handler]
#guard_full_output_values root_log includes [RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, handler]
#guard_full_output_values trace_log includes [wordTrace, coordinate]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.emitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.emitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.root_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.root_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.trace_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.trace_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log
