-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLowSource
/-! Exact query-order laws for the concrete initial client retain the actual getter backend and every original callback operand. Only the original projected public reply is returned; initial private observations stay in client state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
variable {n : Nat} {KemSK S : Type} {source : RegistrationNativeMldsa.Source}
local notation "Template" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
  (n := n) (source := source) (KemSK := KemSK)

/-- Ordinary initial queries execute one actual getter followed by the unchanged observed low callback. -/
theorem client_ordinary_run (implementation : QueryImpl Template (StateT S ProbComp))
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : ClientState n source KemSK) (backend : S) :
    (simulateQ implementation ((clientOrdinary query).run before)).run backend = (do
      let opening ← (implementation (.inl (.inr (.inl ())))).run backend
      let called ← (implementation (.inl (.inl (opening.1.parsedAccepts, .inl query)))).run opening.2
      pure ((RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query called.1.1,
        afterOrdinary query called.1.1
          { before with
            lower := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow none (.inl query) called.1.1
              called.1.2 opening.1 before.lower
            sourceOrdinal := before.sourceOrdinal + 1 }), called.2)) := by
  simp only [clientOrdinary, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient, StateT.run,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- The admitted client challenge adds only the original public receipt after the exact selected callback. -/
theorem client_challenge_run (implementation : QueryImpl Template (StateT S ProbComp))
    (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : ClientState n source KemSK) (backend : S)
    (admitted : !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    (simulateQ implementation ((clientChallenge bit session left right).run before)).run backend = (do
      let opening ← (implementation (.inl (.inr (.inl ())))).run backend
      let called ← (implementation (.inl (.inl (opening.1.parsedAccepts,
        .inl (.inr (.build session (some (if bit then right else left)))))))).run opening.2
      pure ((called.1.1, afterChallenge session left right called.1.1
        (afterSelected bit session left right opening.1 before called.1.1 called.1.2)), called.2)) := by
  simp only [clientChallenge, StateT.run, ite_eq_left admitted, clientSelectedBuild,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- Refused client attempts record only the original public none reply and issue no indexed service query. -/
theorem client_refused_run (implementation : QueryImpl Template (StateT S ProbComp))
    (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : ClientState n source KemSK) (backend : S)
    (refused : ¬ (!before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)) :
    (simulateQ implementation ((clientChallenge bit session left right).run before)).run backend =
      pure ((none, refuseChallenge session left right before), backend) := by
  simp only [clientChallenge, StateT.run, ite_eq_right refused, simulateQ_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_ordinary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_ordinary_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_challenge_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_challenge_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_refused_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_refused_run
