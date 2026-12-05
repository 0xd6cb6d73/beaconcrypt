-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClientInvariant
/-! The completed-query initial stop invariant composes through the same adaptive initial program and its full reached state. The concrete handler obligations remain local to later stop assembly. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (ClientInv NonRead ReadSafe)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK Value Root ObsT WordState : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- The original query invariant threads through one actual adaptive initial-client result. -/
theorem initial_stop_program_inv
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT (WordState × Bool) ProbComp))
    (free : ∀ query, NonRead query → ∀ before result,
      result ∈ support ((word query).run before) → result.2.2 = before.2)
    (blocked : RatchetChain → Prop)
    (reads : ∀ transcript request before result,
      result ∈ support ((word (.read transcript request)).run before) →
        ReadSafe blocked before.2 result.2.2 result.1)
    (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (work : OracleComp Combined Value)
    (client : StateGI Root source KemSK) (before : WordState × Bool)
    (prior : ClientInv blocked client.core before.2)
    (result : Value × (StateGI Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((simulateQ (stack (initialG lastOf refused bit) word) work).run (client, before))) :
    ClientInv blocked result.2.1.core result.2.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (stack (initialG lastOf refused bit) word)
    (fun state => ClientInv blocked state.1.core state.2.2)
    (fun query state valid result present =>
      initial_client_inv word free blocked reads lastOf refused bit query state.1 state.2 valid result present)
    work (client, before) prior result supported
#guard_full_output_values initial_stop_program_inv includes [initial_client_inv, OracleComp.simulateQ_run_preserves_inv_of_query]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_stop_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_stop_program_inv
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
