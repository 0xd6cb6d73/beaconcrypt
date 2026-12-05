-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation
/-! Raw parsing and public projection preserve token-availability accounting, including malformed acceptance and every Build conversion failure. This local adapter theorem is instantiated with the proved actual typed frame, not with a whole-run or confidentiality premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter
open BeaconcryptCore.Refinement
open RegistrationNativeRawAdapter (TypedSpec resultOption)
variable {S : Type}

def typedUpdate : (query : TypedSpec.Domain) → TypedSpec.Range query → (Nat → Bool) → (Nat → Bool)
  | .inr (.accept _), .ok (some handle), before => Function.update before handle true
  | .inr (.build handle _), _, before => Function.update before handle false
  | _, _, before => before

def rawUpdate : (query : RegistrationNativeInterface.Spec.Domain) →
    RegistrationNativeInterface.Spec.Range query → (Nat → Bool) → (Nat → Bool)
  | .inr (.accept _), some handle, before => Function.update before handle true
  | .inr (.build handle _), _, before => Function.update before handle false
  | _, _, before => before

/-- An actual typed step's public token frame is preserved through raw parsing and reply projection. -/
theorem raw (wire : RegistrationNativeWire.Wire) (implementation : QueryImpl TypedSpec (StateT S ProbComp))
    (table : S → Nat → Bool)
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      table result.2 = typedUpdate query result.1 (table before))
    (query : RegistrationNativeInterface.Spec.Domain) (before : S)
    (result : RegistrationNativeInterface.Spec.Range query × S)
    (supported : result ∈ support ((RegistrationNativeRawAdapter.handler wire implementation query).run before)) :
    table result.2 = rawUpdate query result.1 (table before) := by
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
        rfl
      | some actualEd =>
        cases mlParsed : RegistrationNativeWire.parseMldsaPin mlPin with
        | none =>
          simp only [RegistrationNativeRawAdapter.adapter, edParsed, mlParsed, simulateQ_pure, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at supported
          cases supported
          rfl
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
        rfl
      | some packet =>
        simp only [RegistrationNativeRawAdapter.adapter, parsed, simulateQ_map, simulateQ_spec_query,
          StateT.run_map, support_map, Set.mem_image] at supported
        obtain ⟨actual, called, rfl⟩ := supported
        have kept := steps (.inr (.accept packet)) before actual called
        cases reply : actual.1 with
        | fail error | div => simpa only [reply, typedUpdate, rawUpdate, resultOption] using kept
        | ok value => cases value <;> simpa only [reply, typedUpdate, rawUpdate, resultOption] using kept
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

/-- The Slice source interface and its private-application projection produce the same public availability updates as the native raw command. -/
theorem public_update (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query) (before : Nat → Bool) :
    rawUpdate (RegistrationNativePlatformPublicAdapterInterface.nativeCore query)
      (RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.nativeReply query reply) before =
    RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.availability query
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query reply) before := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> first | rfl | (cases reply <;> rfl)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter.public_update' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter.public_update
