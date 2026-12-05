-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceJointRead
/-! The complete original public ledger interpreter preserves the joint source provenance invariant at every public query and adaptive program. Scope is selected at ledger entry, all actual low/read calls are retained, and the final ledger overwrite changes no provenance coordinate. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (lowG ledgerG scopeG)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

local notation "PublicSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P
local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

theorem joint_query_inv (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (query : (PublicSpec).Domain) (before : ClientStateO n source P KemSK)
    (prior : JointInvO cfg.setup.hmac index before) (result : (PublicSpec).Range query × ClientStateO n source P KemSK)
    (supported : result ∈ support ((clientO cfg index target crypto serverKid bounds refused query).run before)) :
    JointInvO cfg.setup.hmac index result.2 := by
  cases query with
  | inr request => exact joint_read_inv cfg index target crypto serverKid bounds refused request before prior result supported
  | inl query =>
      obtain ⟨sc, sw⟩ := before
      unfold clientO at supported
      rw [stack_apply, support_map] at supported
      obtain ⟨x, actual, rfl⟩ := supported
      have unfolded : (ledgerG (source := source) (KemSK := KemSK) lastO crypto serverKid bounds refused (.inl query)).run sc =
          (simulateQ (lowG lastO (scopeG query sc))
            (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run
              sc.ledger)).run sc >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }) := rfl
      rw [unfolded, simulateQ_bind, StateT.run_bind, stack_run] at actual
      simp only [simulateQ_pure, StateT.run_pure, bind_map_left, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at actual
      obtain ⟨u, reached, rfl⟩ := actual
      have kept := OracleComp.simulateQ_run_preserves_inv_of_query
        (stack (lowG lastO (scopeG query sc)) (wordO cfg index target)) (JointInvO cfg.setup.hmac index)
        (joint_low_inv cfg index target (scopeG query sc)) _ (sc, sw) prior u reached
      exact ⟨kept.word, ⟨kept.origins.roots, kept.origins.snapshots⟩, ⟨kept.kinds.roots, kept.kinds.snapshots⟩⟩

theorem joint_program_inv (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {Value : Type} (work : OracleComp PublicSpec Value)
    (before : ClientStateO n source P KemSK) (prior : JointInvO cfg.setup.hmac index before)
    (result : Value × ClientStateO n source P KemSK)
    (supported : result ∈ support ((simulateQ (clientO cfg index target crypto serverKid bounds refused) work).run before)) :
    JointInvO cfg.setup.hmac index result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (clientO cfg index target crypto serverKid bounds refused)
    (JointInvO cfg.setup.hmac index) (fun query state held reached actual =>
      joint_query_inv cfg index target crypto serverKid bounds refused query state held reached actual)
    work before prior result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_program_inv
