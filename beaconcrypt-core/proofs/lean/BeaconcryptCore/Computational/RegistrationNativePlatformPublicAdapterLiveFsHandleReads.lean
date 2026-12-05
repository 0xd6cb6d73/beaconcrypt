-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsPreservation
/-! The full live-read query class satisfies the original fixed byte compiler comparison and both local invariant fields at world zero. Every reply and the complete reached state are retained; later provenance-stop normalization is separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem reads_word : ∀ root query state, queryClass query = .reads → InvW cfg.setup.hmac state →
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state) =
      (wordB cfg index target root query).run (projW cfg.setup.source root state) := by
  intro root query state belongs _prior
  obtain ⟨transcript, request, rfl⟩ := reads_shape query belongs
  simp only [tau, simulateQ_spec_query, wordH]
  exact read_source cfg index root target transcript request state

/-- Actual live reads discharge the fixed source comparison and both invariant fields without a caller callback equation. -/
theorem laws : ClassLaws cfg index target .reads :=
  ⟨reads_presH cfg index target, reads_presB cfg index target, reads_word cfg index target⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.laws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.laws includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_word, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_presH, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_presB, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.decision_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.emit_zero, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.byte_get_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.decision_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.policy_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.token_root_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.token_input_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.kernel_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.skipped_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.emit_zero]
