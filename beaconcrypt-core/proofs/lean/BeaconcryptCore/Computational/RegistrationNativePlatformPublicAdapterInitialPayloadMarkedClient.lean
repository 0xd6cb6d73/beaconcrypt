-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
/-! An internal marker brackets only the actual native Build of an admitted initial challenge. It is absent from network observations, public admission and primitive interfaces. Erasing markers preserves the complete existing monitor, including legitimate private Finish outputs and every refused challenge. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec Admissible challengeEntry)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Native Monitor nativeQuery)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget)

abbrev Spec := Native + (Bool →ₒ Unit)

def forward : QueryImpl Native (OracleComp Spec) := fun query => Spec.query (.inl query)
def forget : QueryImpl Spec (OracleComp Native)
  | .inl query => Native.query query
  | .inr _ => pure ()

def ordinary (query : OrdinarySpec.Domain) : StateT Monitor (OracleComp Spec) (OrdinarySpec.Range query) := fun before =>
  simulateQ forward ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before)

def challenge (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT Monitor (OracleComp Spec) (Option PqxdhServerRegistrationPublication.Response) := fun before =>
  if !before.selected.isSome ∧ Admissible left right then do
    let selected : PublicTarget := ⟨session, before.available session, before.transcript⟩
    let _ ← (Spec.query (.inr true) : OracleComp Spec Unit)
    let reply ← forward (nativeQuery (.inr (.build session (some (if bit then right else left)))))
    let _ ← (Spec.query (.inr false) : OracleComp Spec Unit)
    pure (reply, { before with available := Function.update before.available session false, selected := some selected, transcript := before.transcript ++ [challengeEntry session left right reply] })
  else pure (none, { before with transcript := before.transcript ++ [challengeEntry session left right none] })

def handler (bit : Bool) : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec (StateT Monitor (OracleComp Spec))
  | .inl query => ordinary query
  | .inr (.build session left right) => challenge bit session left right

def compile {A : Type} (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : Monitor := {}) : OracleComp Spec (A × Monitor) :=
  (simulateQ (handler bit) work).run before

private theorem forward_erases {A : Type} (work : OracleComp Native A) : simulateQ forget (simulateQ forward work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, forward, forget]
    apply bind_congr
    intro reply
    exact ih reply

/-- The marker has no effect on ordinary source calls or the complete private monitor. -/
theorem ordinary_erases (query : OrdinarySpec.Domain) (before : Monitor) :
    simulateQ forget ((ordinary query).run before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before :=
  forward_erases _

/-- Admitted and rejected challenges erase to the original public dispatch rule, with the same actual source Build operands. -/
theorem challenge_erases (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor) :
    simulateQ forget ((challenge bit session left right).run before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before := by
  by_cases admitted : !before.selected.isSome ∧ Admissible left right
  · simp only [challenge, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,
      StateT.run, ite_eq_left admitted, simulateQ_bind, simulateQ_spec_query, forward, forget,
      pure_bind, simulateQ_pure]
  · simp only [challenge, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,
      StateT.run, ite_eq_right admitted, simulateQ_pure]

/-- Every internal marked callback erases to the exact original native client callback. -/
theorem query_erases (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (before : Monitor) :
    simulateQ forget ((handler bit query).run before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.handler bit query).run before := by
  cases query with
  | inl query => exact ordinary_erases query before
  | inr command => cases command with
    | build session left right => exact challenge_erases bit session left right before

/-- Erasing private markers retains the complete adaptive native source program, every failure branch and all monitor fields. -/
theorem compile_erases {A : Type} (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : Monitor) :
    simulateQ forget (compile bit work before) =
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [compile, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile,
      simulateQ_pure, StateT.run_pure]
  | query_bind query next ih =>
    simp only [compile, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [query_erases]
    apply bind_congr
    rintro ⟨reply, after⟩
    exact ih reply after

/-- Private marker traffic adds no native command or random draw to the existing fourteen-coordinate resource accounting. -/
theorem native_bound {A : Type} (budget : PqxdhDeploymentInterface.Budget) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work) (before : Monitor) :
    RegistrationNativeInterface.Respects budget (simulateQ forget (compile bit work before)) := by
  rw [compile_erases]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile_bound budget bit work bounded before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.ordinary_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.ordinary_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.query_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.native_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.native_bound
