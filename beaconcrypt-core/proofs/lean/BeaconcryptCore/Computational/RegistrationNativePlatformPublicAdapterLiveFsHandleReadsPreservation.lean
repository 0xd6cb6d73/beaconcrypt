-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsSource
/-! Read-class queries preserve the original private root invariant under their exact boundary mask; byte-shaped handle reads are the same literal read route. -/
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

theorem reads_shape (query : VQuery) (belongs : queryClass query = .reads) :
    ∃ transcript request, query = .read transcript request := by
  cases query with
  | read transcript request => exact ⟨transcript, request, rfl⟩
  | view | kem handle => cases belongs
  | low parsed low =>
    rcases low with ((coin | command) | refused)
    · cases belongs
    · cases command <;> cases belongs
    · cases belongs

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem read_inv (root : RootOutput) (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateH n source P KemSK)
    (result : ReadReply source KemSK × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ (cells cfg root)
      ((readQueryH cfg.created cfg.credential target transcript request).run before))) :
    InvW cfg.setup.hmac result.2 := by
  rw [read_run cfg root target transcript request before, mem_support_pure_iff] at supported
  exact supported.symm ▸ RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.inv_mask cfg.setup.hmac before prior


theorem reads_presH : ∀ root query state, queryClass query = .reads → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg index target query).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  obtain ⟨transcript, request, rfl⟩ := reads_shape query belongs
  exact read_inv cfg target root transcript request state result prior supported


theorem reads_presB : ∀ root query state, queryClass query = .reads → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state)),
      InvW cfg.setup.hmac result.2 := by
  intro root query state belongs prior result supported
  obtain ⟨transcript, request, rfl⟩ := reads_shape query belongs
  simp only [tau, simulateQ_spec_query, wordH] at supported
  exact read_inv cfg target root transcript request state result prior supported


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.read_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_presH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_presH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_presB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.reads_presB
