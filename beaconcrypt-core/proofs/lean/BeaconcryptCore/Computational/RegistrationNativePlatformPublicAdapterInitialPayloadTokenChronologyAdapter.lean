-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter
/-! Exact source token-content provenance crosses actual raw parsing and reply projection. Malformed pins and packets execute their unchanged native refusal branch; successful raw Accept keeps its actual fresh session ordinal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame (Extension introduced acceptedHandle)
open RegistrationNativeRawAdapter (resultOption)
variable {S : Type}

private theorem unchanged (before : List (Option peer.ConsumedRegistration)) : Extension before before none :=
  ⟨Nat.le_refl _, fun _ _ found => Or.inl found, fun _ impossible => by cases impossible⟩

def rawIntroduced : (query : RegistrationNativeInterface.Spec.Domain) → RegistrationNativeInterface.Spec.Range query → Option Nat
  | .inr (.accept _), reply => reply
  | _, _ => none

/-- Actual raw parsing and result projection retain the complete token-content extension facts of their actual typed callback. -/
theorem raw (wire : RegistrationNativeWire.Wire) (implementation : QueryImpl TypedSpec (StateT S ProbComp))
    (table : S → List (Option peer.ConsumedRegistration))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      Extension (table before) (table result.2) (introduced query result.1))
    (query : RegistrationNativeInterface.Spec.Domain) (before : S)
    (result : RegistrationNativeInterface.Spec.Range query × S)
    (supported : result ∈ support ((RegistrationNativeRawAdapter.handler wire implementation query).run before)) :
    Extension (table before) (table result.2) (rawIntroduced query result.1) := by
  unfold RegistrationNativeRawAdapter.handler at supported
  rw [QueryImpl.apply_compose] at supported
  cases query with
  | inl coin =>
    simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
    exact steps (.inl coin) before result supported
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      cases edParsed : PqxdhDeploymentInterface.parsePin edPin with
      | none =>
        simp only [RegistrationNativeRawAdapter.adapter, edParsed, simulateQ_pure, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at supported
        cases supported
        exact unchanged (table before)
      | some actualEd =>
        cases mlParsed : RegistrationNativeWire.parseMldsaPin mlPin with
        | none =>
          simp only [RegistrationNativeRawAdapter.adapter, edParsed, mlParsed, simulateQ_pure, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at supported
          cases supported
          exact unchanged (table before)
        | some actualMl =>
          simp only [RegistrationNativeRawAdapter.adapter, edParsed, mlParsed, simulateQ_map, simulateQ_spec_query,
            StateT.run_map, support_map, Set.mem_image] at supported
          obtain ⟨actual, called, rfl⟩ := supported
          exact steps (.inr (.create actualEd actualMl keyId)) before actual called
    | accept bytes =>
      cases parsed : RegistrationNativeWire.readInit wire bytes with
      | none =>
        simp only [RegistrationNativeRawAdapter.adapter, parsed, simulateQ_pure, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at supported
        cases supported
        exact unchanged (table before)
      | some packet =>
        simp only [RegistrationNativeRawAdapter.adapter, parsed, simulateQ_map, simulateQ_spec_query,
          StateT.run_map, support_map, Set.mem_image] at supported
        obtain ⟨actual, called, rfl⟩ := supported
        have kept := steps (.inr (.accept packet)) before actual called
        cases reply : actual.1 with
        | fail error | div => simpa only [reply, introduced, acceptedHandle, rawIntroduced, resultOption] using kept
        | ok value => cases value <;> simpa only [reply, introduced, acceptedHandle, rawIntroduced, resultOption] using kept
    | bundle owner =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_map, simulateQ_spec_query,
        StateT.run_map, support_map, Set.mem_image] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact steps (.inr (.bundle owner)) before actual called
    | build session payload =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_map, simulateQ_spec_query,
        StateT.run_map, support_map, Set.mem_image] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact steps (.inr (.build session (RegistrationNativeRawAdapter.application payload))) before actual called
    | finish owner bytes =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_map, simulateQ_spec_query,
        StateT.run_map, support_map, Set.mem_image] at supported
      obtain ⟨actual, called, rfl⟩ := supported
      exact steps (.inr (.finish owner (RegistrationNativeWire.readResponse wire bytes))) before actual called
    | hmac key message =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
      exact steps (.inr (.hmac key message)) before result supported
    | hash bytes =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
      exact steps (.inr (.hash bytes)) before result supported
    | serverSend key plaintext =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
      exact steps (.inr (.serverSend key plaintext)) before result supported
    | serverRaw bytes =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
      exact steps (.inr (.serverRaw bytes)) before result supported
    | beaconSend owner plaintext =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
      exact steps (.inr (.beaconSend owner plaintext)) before result supported
    | beaconRaw owner bytes =>
      simp only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] at supported
      exact steps (.inr (.beaconRaw owner bytes)) before result supported


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter.raw
