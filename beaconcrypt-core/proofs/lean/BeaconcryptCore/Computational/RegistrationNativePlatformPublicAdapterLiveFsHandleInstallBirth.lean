-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildPreservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFinishPreservation
/-! The public birth class contains exactly raw Build and Finish. Their complete source and actual invariant theorems discharge all three promoted layer obligations, with every failure branch retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery tau)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

theorem birth_shape (query : VQuery) (belongs : queryClass query = .birth) :
    (∃ parsed token payload, query = .low parsed (.inl (.inr (.build token payload)))) ∨
    (∃ parsed owner raw, query = .low parsed (.inl (.inr (.finish owner raw)))) := by
  cases query with
  | view => cases belongs
  | read transcript request => cases belongs
  | kem handle => cases belongs
  | low parsed query =>
    cases query with
    | inr query => cases belongs
    | inl query =>
      cases query with
      | inl coin => cases belongs
      | inr command =>
        cases command <;> simp only [queryClass] at belongs
        all_goals first | contradiction | exact Or.inl ⟨_, _, _, rfl⟩ | exact Or.inr ⟨_, _, _, rfl⟩

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem birth_presH : ∀ root query state, queryClass query = .birth → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg index target query).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  rcases birth_shape query belongs with ⟨parsed, token, payload, rfl⟩ | ⟨parsed, owner, raw, rfl⟩
  · exact low_build_inv_simulated cfg index (cells cfg root) parsed token payload state result prior supported
  · exact low_finish_inv_simulated cfg index (cells cfg root) parsed owner raw state result prior supported

theorem birth_presB : ∀ root query state, queryClass query = .birth → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  rcases birth_shape query belongs with ⟨parsed, token, payload, rfl⟩ | ⟨parsed, owner, raw, rfl⟩
  · exact tau_build_inv cfg index target root (interp cfg root) parsed token payload state result prior supported
  · exact tau_finish_inv cfg index target root (interp cfg root) parsed owner raw state result prior supported

theorem birth_word : ∀ root query state, queryClass query = .birth → InvW cfg.setup.hmac state →
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state) =
      (wordB cfg index target root query).run (projW cfg.setup.source root state) := by
  intro root query state belongs prior
  rcases birth_shape query belongs with ⟨parsed, token, payload, rfl⟩ | ⟨parsed, owner, raw, rfl⟩
  · exact build_word cfg index target root parsed token payload state prior
  · exact finish_word cfg index target root parsed owner raw state prior

theorem birth_laws : ClassLaws cfg index target .birth :=
  ⟨birth_presH cfg index target, birth_presB cfg index target, birth_word cfg index target⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_shape
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_presH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_presH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_presB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_presB
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_word
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.birth_laws
