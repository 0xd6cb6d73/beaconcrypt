-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildStages
/-! Actual successful complete-publication support contains its own earlier successful source first record. Its same kernel survives the complete dynamic hash/sign/write suffix, with all source intermediate and final states retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut
variable {S : Type}

/-- Successful current complete publication necessarily contains the actual successful first-record callback and its exact surviving kernel. -/
theorem first_record (implementation : QueryImpl RegistrationNativePlatformPublicAdapterBuildPublication.Spec (StateT S ProbComp))
    (initial : registration.ServerInitialKdf) (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildStages.code initial)).run before)) :
    ∃ hashed middle, (.ok (.Ok hashed), middle) ∈ support ((implementation (.inl initial)).run before) ∧
      (.ok (.Ok published), after) ∈ support
        ((RegistrationNativePlatformServerPublication.program
          (fun query => implementation (.inr (.inl query)))
          (fun signed => implementation (.inr (.inr signed))) hashed).run middle) ∧
      published.kernel = hashed.kernel := by
  rw [RegistrationNativePlatformPublicAdapterBuildStages.interpret] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨first, middle⟩, called, continued⟩ := supported
  cases first with
  | fail error | div =>
    simp [RegistrationNativePlatformServerPublication.continueResult, StateT.run_pure] at continued
  | ok first => cases first with
    | Err previous =>
      simp [RegistrationNativePlatformServerPublication.continueResult, StateT.run_pure] at continued
    | Ok hashed =>
      have retained := RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePublication.program_retains
        (fun query => implementation (.inr (.inl query)))
        (fun signed => implementation (.inr (.inr signed))) hashed published middle after continued
      exact ⟨hashed, middle, called, continued, retained.1⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut.first_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPublicationCut.first_record
