-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape
/-! Every queried root of the actual finite agreement controller has the source FF32 prefix and fixed PQXDH label. Query admission is derived from the actual initial phase and literal source edges for every primitive reply, including rejected continuations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries
open BeaconcryptCore.Refinement
open RegistrationAgreementExecutor

def Admitted : Request → Prop
  | .root request => (absBytes request.input).take 32 = Pqxdh.padFF32 ∧ absBytes request.info = Pqxdh.INFO_PQ
  | _ => True

private theorem bind_supported {I A B : Type} {spec : OracleSpec I}
    (work : OracleComp spec A) (next : A → OracleComp spec B) (allowed : I → Prop)
    (first : work.AllQueriesSatisfy allowed)
    (rest : ∀ value ∈ support work, (next value).AllQueriesSatisfy allowed) :
    (work >>= next).AllQueriesSatisfy allowed := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    simpa only [pure_bind] using rest value (by simp)
  | query_bind query tail ih =>
    simp only [bind_assoc, allQueriesSatisfy_query_bind_iff] at first ⊢
    refine ⟨first.1, fun reply => ih reply (first.2 reply) ?_⟩
    exact fun value member => rest value ((mem_support_bind_iff _ _ _).mpr ⟨reply, by simp, member⟩)

private theorem input_eq (pending : agreement.RootKdfPending) :
    RegistrationNativePlatformPublicAdapterArchivalRootShape.input pending = KeyAgreement.candidateInput pending.candidate := by
  cases pending with
  | mk candidate => cases candidate <;> rfl

/-- An admitted actual pending root submits its retained FF32 input and the literal PQXDH label. -/
theorem pending_admitted (pending : agreement.RootKdfPending)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootShape.Valid (.RootKdf pending))
    (request : agreement.RootKdfRequest) (requested : pending.request = .ok request) : Admitted (.root request) := by
  obtain ⟨actual, asked, same, info⟩ := KeyAgreement.root_request_refines pending
  have sameRequest : actual = request := RustM.ok.inj (asked.symm.trans requested)
  subst request
  exact ⟨by simpa only [same, RegistrationNativePlatformPublicAdapterArchivalRootShape.Valid, input_eq] using valid,
    by simp only [info, absBytes_PQXDH_INFO]⟩

private theorem getter_safe {A : Type} (getter : RustM A) (call : A → Request)
    (resume : (value : A) → Spec.Range (call value) → RustM agreement.AgreementEffect)
    (admitted : ∀ value, getter = .ok value → Admitted (call value)) :
    (continueWith getter (fun value => do
      let reply ← Spec.query (call value)
      pure (resume value reply))).AllQueriesSatisfy Admitted := by
  cases getter with
  | fail error | div => trivial
  | ok value => exact ⟨admitted value rfl, fun _ => trivial⟩

/-- A single actual step queries only admitted source root inputs and the literal fixed label. -/
theorem step_admitted (initial : agreement.AgreementEffect)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootShape.Valid initial) :
    (step initial).AllQueriesSatisfy Admitted := by
  cases initial with
  | RootKdf pending =>
    apply getter_safe
    exact pending_admitted pending valid
  | ConvertSecret pending =>
    exact getter_safe pending.secret_role .convertSecret (fun _ => pending.resume) (fun _ _ => True.intro)
  | GenerateEphemeral pending =>
    exact getter_safe pending.role .generate (fun _ => pending.resume) (fun _ _ => True.intro)
  | ConvertPublic pending | Encapsulate pending | Decapsulate pending | Dh pending =>
    apply getter_safe
    exact fun _ _ => True.intro
  | Rejected aborted | ServerComplete completed | BeaconComplete completed => trivial

/-- Every actual finite agreement continuation preserves root-query admission for all replies and every fuel boundary. -/
theorem drive_admitted (fuel : Nat) (initial : agreement.AgreementEffect)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootShape.Valid initial) :
    (drive fuel initial).AllQueriesSatisfy Admitted := by
  induction fuel generalizing initial with
  | zero => trivial
  | succ fuel ih =>
    apply bind_supported (step initial) _ Admitted (step_admitted initial valid)
    intro result supported
    cases result with
    | fail error | div => trivial
    | ok phase => exact ih phase (RegistrationNativePlatformPublicAdapterArchivalRootShape.step_valid (step_sound initial phase supported))

/-- Complete actual Server entry, including replay rejection, issues only source-shaped fixed-label root queries. -/
theorem server_admitted (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (server control status authenticated).AllQueriesSatisfy Admitted := by
  cases status <;> apply drive_admitted 9
  all_goals trivial

attribute [local irreducible] drive

/-- Complete actual Beacon entry preserves fixed-label source root queries across every identity and pin rejection. -/
theorem beacon_admitted (authenticated : registration.AuthenticatedResponse) :
    (beacon authenticated).AllQueriesSatisfy Admitted := by
  by_cases identifier : authenticated.control.expected_server_binding.identity_key_id.val =
    authenticated.binding.server_pin.binding.identity_key_id.val
  all_goals by_cases key : absBytes authenticated.control.expected_server_binding.identity_public_key =
    absBytes authenticated.binding.server_pin.binding.identity_public_key
  all_goals simp [beacon, agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
    pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
    session.ServerAuthenticationPin.impl.binding, core.Array.Insts.CoreCmpPartialEqArray.ne,
    array_eq_abs, pqxdh.beacon_abort_init, agreement.AgreementState.new, ratchet.RatchetChain.from_bytes,
    identifier, key, continueWith]
  all_goals exact drive_admitted 9 _ (by trivial)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.pending_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.pending_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.step_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.step_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.drive_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.drive_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.server_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.server_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.beacon_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries.beacon_admitted
