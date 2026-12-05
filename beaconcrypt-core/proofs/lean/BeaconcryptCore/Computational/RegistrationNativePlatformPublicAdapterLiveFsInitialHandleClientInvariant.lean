-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClient
/-! Canonical initial bookkeeping transports the original completed-query stop/disclosure invariant through ordinary callbacks, both challenge branches and explicit-transcript reads. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (tick)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (ClientInv NonRead)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- Every completed initial query preserves the original marker/flag-or-disclosed-value invariant. -/
theorem initial_client_inv {Root ObsT WordState : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT (WordState × Bool) ProbComp))
    (free : ∀ query, NonRead query → ∀ before result,
      result ∈ support ((word query).run before) → result.2.2 = before.2)
    (blocked : RatchetChain → Prop)
    (reads : ∀ transcript request before result,
      result ∈ support ((word (.read transcript request)).run before) →
        RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ReadSafe blocked before.2 result.2.2 result.1)
    (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (client : StateGI Root source KemSK) (before : WordState × Bool)
    (prior : ClientInv blocked client.core before.2)
    (result : (Combined).Range query × (StateGI Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (initialG lastOf refused bit) word query).run (client, before))) :
    ClientInv blocked result.2.1.core result.2.2.2 := by
  rw [stack_apply, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      simp only [initialG, StateT.run, simulateQ_bind, simulateQ_pure] at first
      change actual ∈ support ((simulateQ word ((lowG lastOf none (.inl ordinary)).run client.core)).run before >>= fun returned =>
        pure ((RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project ordinary returned.1.1,
          { client with
            core := returned.1.2,
            sourceOrdinal := client.sourceOrdinal + 1,
            transcript := client.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry.mk (.inl ordinary) (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project ordinary returned.1.1)],
            application := client.application ++ RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.applicationReply ordinary returned.1.1 }), returned.2)) at first
      obtain ⟨returned, lowRun, final⟩ := mem_support_bind_peel _ _ first
      have same := eq_of_mem_support_pure _ final
      subst actual
      apply RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_query_inv word free blocked lastOf none (.inl ordinary) client.core before prior
        (returned.1.1, (returned.1.2, returned.2))
      rw [stack_apply, support_map]
      exact ⟨returned, lowRun, rfl⟩
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run] at first
        split at first
        · simp only [simulateQ_bind, simulateQ_pure] at first
          change actual ∈ support ((simulateQ word ((lowViewG lastOf none (.inl (.inr (.build session (some (if bit then right else left)))))).run client.core)).run before >>= fun returned =>
            pure ((returned.1.1.1,
              { client with
                core := returned.1.2,
                selected := some ⟨session, left, right, returned.1.1.2, client.core.roots, client.transcript, client.core.history.position, client.sourceOrdinal⟩,
                sourceOrdinal := client.sourceOrdinal + 1,
                transcript := client.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right returned.1.1.1] }), returned.2)) at first
          obtain ⟨returned, lowRun, final⟩ := mem_support_bind_peel _ _ first
          have same := eq_of_mem_support_pure _ final
          subst actual
          apply lowViewG_query_inv word free blocked lastOf none _ client.core before prior
            (returned.1.1, (returned.1.2, returned.2))
          rw [stack_apply, support_map]
          exact ⟨returned, lowRun, rfl⟩
        · simp only [simulateQ_pure] at first
          subst actual
          apply RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend blocked client.core _ before.2 prior
          exact ⟨fun flagged => flagged, fun _ recorded => recorded⟩
  | inr request =>
    simp only [initialG, StateT.run, simulateQ_bind, simulateQ_pure] at first
    change actual ∈ support ((simulateQ word ((readT (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix client.transcript) refused request).run client.core)).run before >>= fun returned =>
      pure ((returned.1.1, { client with core := returned.1.2 }), returned.2)) at first
    obtain ⟨returned, readRun, final⟩ := mem_support_bind_peel _ _ first
    have same := eq_of_mem_support_pure _ final
    subst actual
    apply readT_query_inv word free blocked reads _ refused request client.core before prior
      (returned.1.1, (returned.1.2, returned.2))
    rw [stack_apply, support_map]
    exact ⟨returned, readRun, rfl⟩

#guard_full_output_values initial_client_inv includes [readT_query_inv, lowViewG_query_inv, RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_query_inv, RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_client_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_client_inv
