-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Context Binding State Spec step)
variable {n : Nat} {E KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- The public candidate parser verifies the exact registration tuple carried by this same authentication context. -/
def Verified (crypto : Pqxdh.Crypto) (context : Context) : Prop :=
  PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate context.packet) =
    some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)

/-- Pending authentication and every retained binding preserve their own authenticated packet/tuple relation. -/
def Invariant (crypto : Pqxdh.Crypto) (state : State) : Prop :=
  (∀ context, state.context = some context → Verified crypto context) ∧
    ∀ binding ∈ state.retained, Verified crypto binding.context

/-- The local output check is nontrivial only for the actual successful authenticate leaf. -/
def Authenticated (crypto : Pqxdh.Crypto) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query → Prop :=
  match query with
  | .inl (.inr (.authenticate _ packet)) => fun reply => match reply with
    | .ok (_, .Accepted authenticated) => Verified crypto ⟨packet, authenticated⟩
    | _ => True
  | _ => fun _ => True

/-- Cold private receipts contain no unauthenticated pending context or retained binding. -/
theorem empty (crypto : Pqxdh.Crypto) : Invariant crypto ⟨none, none, []⟩ := by
  simp [Invariant]

/-- The literal receipt step copies the same verified authentication context into each successful retention and retains it through all other effects/failures. -/
theorem step_invariant (crypto : Pqxdh.Crypto)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (before : State) (prior : Invariant crypto before) (checked : Authenticated crypto query reply) :
    Invariant crypto (step query reply before) := by
  rcases query with (native | current) | ((primitive | root) | hmac)
  · exact prior
  · cases current <;> try exact prior
    case authenticate pin packet =>
      cases reply with
      | fail error => simpa [step, Invariant] using prior.2
      | div => simpa [step, Invariant] using prior.2
      | ok value =>
        rcases value with ⟨events, acceptance⟩
        cases acceptance <;> simp_all [step, Invariant, Authenticated]
    case retain accepted =>
      cases reply with
      | fail error => exact prior
      | div => exact prior
      | ok value =>
        cases value with
        | none => exact prior
        | some handle =>
          cases found : before.context <;> cases pending : before.pending <;>
            simp_all [step, Invariant, List.mem_append, or_imp]
  · exact prior
  · exact prior
  · exact prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Verified

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Authenticated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.Authenticated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.step_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.step_invariant
