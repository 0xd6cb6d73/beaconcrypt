-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceWordGrow
/-! The actual public read client preserves the joint source provenance invariant, including all policy/stopped/value and optional KEM branches. It keeps current roots and ordered snapshots while retaining real disclosure history and flag updates. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (readG)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem joint_read_inv (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) (request : Request) (before : ClientStateO n source P KemSK)
    (prior : JointInvO cfg.setup.hmac index before)
    (result : Option (Secret source KemSK) × ClientStateO n source P KemSK)
    (supported : result ∈ support ((clientO cfg index target crypto serverKid bounds refused (.inr request)).run before)) :
    JointInvO cfg.setup.hmac index result.2 := by
  obtain ⟨sc, sw⟩ := before
  unfold clientO at supported
  rw [stack_apply, support_map] at supported
  obtain ⟨x, actual, rfl⟩ := supported
  change x ∈ support ((simulateQ (wordO cfg index target) ((readG (ObsT := ObsO) refused request).run sc)).run sw) at actual
  have returned : x.1 ∈ support ((readG (ObsT := ObsO) refused request).run sc) := by
    apply OracleComp.support_simulateQ_run'_subset (wordO cfg index target) _ sw
    rw [StateT.run'_eq, support_map]
    exact ⟨x, actual, rfl⟩
  obtain ⟨roots, snapshots⟩ := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.read_keeps refused request sc x.1 returned
  have wordAfter := wordO_program_inv cfg index target _ sw prior.word x actual
  obtain ⟨suffix, appended⟩ := wordO_program_grow cfg index target _ sw prior.word x actual
  have logAppend : labelsH x.2.1.1.2.2 = labelsH sw.1.1.2.2 ++ labelsH suffix := by
    simp only [labelsH, appended, List.filterMap_append]
  have origins := clientOrigins_append index (labelsH sw.1.1.2.2) (labelsH suffix) sc prior.origins
  rw [← logAppend] at origins
  refine ⟨wordAfter, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro owner info found
    exact origins.roots owner info (by simpa only [roots] using found)
  · intro snapshot inside info found
    exact origins.snapshots snapshot (by simpa only [snapshots] using inside) info found
  · intro owner info found
    exact prior.kinds.roots owner info (by simpa only [roots] using found)
  · intro snapshot inside info found
    exact prior.kinds.snapshots snapshot (by simpa only [snapshots] using inside) info found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_read_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_read_inv
