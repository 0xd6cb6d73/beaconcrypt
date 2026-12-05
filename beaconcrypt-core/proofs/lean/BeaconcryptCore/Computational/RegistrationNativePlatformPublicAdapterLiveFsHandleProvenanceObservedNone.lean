-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCurrentNoneAuthentication
/-! The actual observed and raw Accept wrappers cannot conceal a newly retained token under a public no-token reply. Malformed parsing and every negative typed outcome retain exactly the original Server slots. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

variable (reserve : StateT P ProbComp Bool)

attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "currentH" => acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
local notation "OState" => List (Option Handle) × StateH n source P KemSK
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (afterPin accept typedAccept)

theorem accept_observed_none (packet : registration.InitPacket) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support
      ((acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions :=
  current_typed_accept_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet before result supported noToken

theorem accept_none (packet : registration.InitPacket) (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support
      ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1.1 = none) :
    result.2.1.1.server.sessions = before.1.1.server.sessions := by
  simp only [acceptH, runObservedH, StateT.run, support_map] at supported
  obtain ⟨observed, first, rfl⟩ := supported
  exact accept_observed_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
    packet ([], before) observed first noToken

variable {E : Type} [primitives : AdapterSealPrimitive.Operations]

theorem low_accept_none (cfg : Runtime n source P KemSK E base) (rootIndex parsed : Nat)
    (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before))
    (noToken : result.1.1 = none) : result.2.1.1.server.sessions = before.1.1.server.sessions := by
  rw [low_accept_run cfg rootIndex parsed raw before] at supported
  split at supported
  · simp only [mem_support_pure_iff] at supported
    exact supported.symm ▸ rfl
  · simp only [support_map] at supported
    obtain ⟨typed, first, rfl⟩ := supported
    exact accept_none cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge _ rootIndex cfg.reserveRegistration _ before typed first noToken

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_observed_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_observed_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_none
