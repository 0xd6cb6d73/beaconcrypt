-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRaw
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordClasses
/-! Both promoted roots-class preservation obligations follow from the actual raw Accept controller. The observation map changes only the returned observations and preserves the reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery tau)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The roots class is exactly the original public raw Accept syntax. -/
theorem roots_shape (query : VQuery) (belongs : queryClass query = .roots) :
    ∃ parsed raw, query = .low parsed (.inl (.inr (.accept raw))) := by
  cases query with
  | view => cases belongs
  | read transcript request => cases belongs
  | kem handle => cases belongs
  | low parsed query =>
      rcases query with ((coin | command) | refused)
      · cases belongs
      · cases command <;> try cases belongs
        exact ⟨_, _, rfl⟩
      · cases belongs

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Mapping the actual Accept observations preserves its entire reached opaque state without an injectivity condition. -/
theorem tau_accept_inv (root : PqxdhSecretInputKdf.RootOutput) (f : Handle → ratchet.RatchetChain)
    (parsed : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Nat × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg rootIndex target)
        (tau f (.low parsed (.inl (.inr (.accept raw)))))).run before))) :
    InvW cfg.setup.hmac result.2 := by
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact low_accept_inv_simulated cfg rootIndex parsed (cells cfg root) raw before actual prior first

/-- Every actual roots-class handle query preserves the full invariant at world zero. -/
theorem roots_presH : ∀ root query state, queryClass query = .roots → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg rootIndex target query).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  obtain ⟨parsed, raw, rfl⟩ := roots_shape query belongs
  exact low_accept_inv_simulated cfg rootIndex parsed (cells cfg root) raw state result prior supported

/-- Every actual roots-class query transported by F21t preserves the same full invariant at world zero. -/
theorem roots_presB : ∀ root query state, queryClass query = .roots → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg rootIndex target) (tau (interp cfg root) query)).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  obtain ⟨parsed, raw, rfl⟩ := roots_shape query belongs
  exact tau_accept_inv cfg rootIndex target root (interp cfg root) parsed raw state result prior supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_shape
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.tau_accept_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.tau_accept_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_presH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_presH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_presB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_presB
