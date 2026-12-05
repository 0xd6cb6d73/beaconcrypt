-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceServerProgress
/-! Full original Current Accept programs preserve exact source receipt and handle observation order in every authentication, replay, failure, retention and completed branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

variable (reserve : StateT P ProbComp Bool)

theorem accept_handler_progress
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index query).run before)) :
    ReceiptProgress index before result.2 := by
  cases query with
  | inl retained =>
      cases retained with
      | inl driver =>
          exact server_query_progress setup checks representation seed selected pairs publicKey challenge exposed index driver before result supported
      | inr ready =>
          simp only [acceptHandlerH, lift_observed_run, support_map] at supported
          obtain ⟨actual, first, rfl⟩ := supported
          have fields := retain_fields ready before.2 actual first
          exact receiptProgress_fields index before _ fields.2.2 fields.2.1 rfl
  | inr side =>
      exact receiptProgress_frame index before result.2
        (server_side_frame setup reserve side before result supported)
        (server_side_observed setup reserve side before result supported)

theorem accept_program_progress
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index) work).run before)) :
    ReceiptProgress index before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ receiptProgress_refl index before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact receiptProgress_trans index before actual.2 result.2
        (accept_handler_progress setup checks representation seed selected pairs publicKey challenge exposed index reserve query before actual first)
        (ih actual.1 actual.2 result rest)

theorem accept_observed_progress (packet : registration.InitPacket)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before)) :
    ReceiptProgress index before result.2 :=
  accept_program_progress setup checks representation seed selected pairs publicKey challenge exposed index reserve _ before result supported

theorem accept_progress (packet : registration.InitPacket) (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before)) :
    ReceiptProgress index ([], before) (result.1.2, result.2) := by
  simp only [acceptH, runObservedH, StateT.run, support_map] at supported
  obtain ⟨observed, first, rfl⟩ := supported
  exact accept_observed_progress setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet ([], before) observed first

variable {E : Type} [primitives : AdapterSealPrimitive.Operations]

theorem low_accept_progress (cfg : Runtime n source P KemSK E base) (rootIndex parsed : Nat)
    (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before)) :
    ReceiptProgress rootIndex ([], before) (result.1.2, result.2) := by
  rw [low_accept_run cfg rootIndex parsed raw before] at supported
  split at supported
  · simp only [mem_support_pure_iff] at supported
    exact supported.symm ▸ receiptProgress_refl rootIndex ([], before)
  · simp only [support_map] at supported
    obtain ⟨typed, first, rfl⟩ := supported
    exact accept_progress cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge _ rootIndex cfg.reserveRegistration _ before typed first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_handler_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_handler_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_program_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_program_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_observed_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_observed_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_progress
