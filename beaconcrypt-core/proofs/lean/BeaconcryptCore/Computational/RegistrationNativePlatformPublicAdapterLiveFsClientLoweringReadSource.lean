-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
/-! The exact read execution retains the backend after Get, preserves history on policy stop and records every other optional reply. No purity law for an arbitrary backend is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (getClient)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {n : Nat} {KemSK S : Type} {source : RegistrationNativeMldsa.Source}

/-- The complete read run uses the actual Get successor and the actual optional answer successor, including refusal. -/
theorem run_source (implementation : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (request : Request) (before : ClientState n source KemSK) (backend : S) :
    (simulateQ implementation ((clientRead created credential policy refused request).run before)).run backend = (do
      let opened ← (implementation (.inl (.inr (.inl ())))).run backend
      if policy before.ledger.ledger.transcript opened.1 request then
        pure ((none, { before with flag := true }), opened.2)
      else do
        let read ← (simulateQ implementation (answer created credential refused request opened.1)).run opened.2
        pure ((read.1, afterRead request read.1 before), read.2)) := by
  simp only [clientRead, getClient, StateT.run, simulateQ_bind, simulateQ_spec_query]
  change (do
    let opened ← (implementation (.inl (.inr (.inl ())))).run backend
    (simulateQ implementation (if policy before.ledger.ledger.transcript opened.1 request then
      pure (none, { before with flag := true })
    else do
      let reply ← answer created credential refused request opened.1
      pure (reply, afterRead request reply before))).run opened.2) = _
  apply bind_congr
  intro opened
  split
  all_goals simp only [simulateQ_pure, simulateQ_bind]
  all_goals rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source
