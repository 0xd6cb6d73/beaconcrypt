-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual initial-payload challenger prefix contains its reserved KEM pair at the picked owner position before any Build succeeds. No public-key uniqueness is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
open PqxdhServerAuthExperiment (Setup)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
variable {I KemSK : Type} {base : OracleSpec I}

private theorem profile_selected (setup : Setup base KemSK) (count : Nat) (selected : Fin (count + 1))
    (profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK)
    (supported : profile ∈ support (RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem count selected)) :
    count ≤ profile.pairs.length ∧ ∃ chosen, profile.pairs[selected.val]? = some chosen ∧ chosen.1 = profile.publicKey := by
  simp only [RegistrationNativeG3NativeRepeatUniformBound.prior, mem_support_bind_iff] at supported
  obtain ⟨chosen, _chosen, others, _others, pair, _pair, returned⟩ := supported
  simp only [mem_support_pure_iff] at returned
  cases returned
  refine ⟨by simp only [List.length_ofFn]; omega, chosen, ?_, rfl⟩
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using PqxdhLiveKemSelection.selected_index [] selected chosen others

/-- Every actual hidden-game prefix contains the reserved KEM public key at the exact picked owner index, before any publication or challenge-Build success. -/
theorem draw_selected (setup : Setup base KemSK) (budget : Budget) (target : Target budget)
    (prefixValue : Prefix KemSK) (supported : prefixValue ∈ support (draw setup budget target)) :
    budget.create ≤ prefixValue.profile.pairs.length ∧ ∃ chosen,
      prefixValue.profile.pairs[target.2.val]? = some chosen ∧ chosen.1 = prefixValue.profile.publicKey := by
  simp only [draw, mem_support_bind_iff] at supported
  obtain ⟨seed, _seed, scalar, _scalar, profile, sampled, candidate, _candidate, returned⟩ := supported
  simp only [mem_support_pure_iff] at returned
  cases returned
  exact profile_selected setup budget.create target.2 profile sampled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile.draw_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile.draw_selected

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile.draw_selected includes [BeaconcryptCore.Computational.PqxdhLiveKemSelection.selected_index]
