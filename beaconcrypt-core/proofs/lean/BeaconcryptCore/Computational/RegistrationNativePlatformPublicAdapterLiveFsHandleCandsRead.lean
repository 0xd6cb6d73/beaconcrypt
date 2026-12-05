-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
/-! A completed original read records at most one disclosure observation, including optional KEM absence and refusal. Policy and stopped replies keep the history unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT WordState : Type}

theorem readK_observations (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Root source KemSK) (decision : ReadReply source KemSK)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support (readK (ObsT := ObsT) refused request before decision)) :
    result.2.history.observations.length ≤ before.history.observations.length + 1 := by
  cases decision
  all_goals simp only [readK, mem_support_pure_iff] at supported
  all_goals simp_all [RegistrationNativePlatformPublicAdapterLiveDisclosure.note]
  split at supported
  all_goals try simp_all
  split_ifs at supported
  all_goals aesop
/-- The complete read decision and continuation records at most one observation for any oracle answers. -/
theorem readG_observations (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Root source KemSK)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support ((readG (ObsT := ObsT) refused request).run before)) :
    result.2.history.observations.length ≤ before.history.observations.length + 1 := by
  exact (OracleComp.mem_support_bind_peel _ _ supported).elim fun decision ⟨_first, rest⟩ =>
    readK_observations refused request before decision result rest

/-- Actual stateful Word interpretation can only restrict the raw read's possible replies. -/
theorem read_observations {WordState : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Root source KemSK) (privateState : WordState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      StateG Root source KemSK) × WordState)
    (supported : result ∈ support ((simulateQ word ((readG refused request).run before)).run privateState)) :
    result.1.2.history.observations.length ≤ before.history.observations.length + 1 := by
  apply readG_observations (ObsT := ObsT) refused request before result.1
  apply OracleComp.support_simulateQ_run'_subset word _ privateState
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readK_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readK_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readG_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readG_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.read_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.read_observations
