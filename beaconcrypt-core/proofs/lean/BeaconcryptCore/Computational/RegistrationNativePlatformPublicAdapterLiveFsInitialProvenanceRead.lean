-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceJointRead
/-! Initial reads use their explicit designation transcript while changing only root-valued client coordinates. The original read continuation and complete reached Word state remain part of the same computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (readT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

set_option backward.isDefEq.respectTransparency false in
/-- Root and observation maps retain the same explicit transcript and complete read result. -/
theorem readT_naturalG {A B ObsA ObsB : Type} (f : A → B) (g : ObsA → ObsB)
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat)
    (request : Request) (before : StateG A source KemSK) :
    simulateQ (tauG f g) ((readT (ObsT := ObsB) transcript refused request).run (mapClientG f before)) =
      Prod.map id (mapClientG f) <$> (readT (ObsT := ObsA) transcript refused request).run before := by
  simp only [readT, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, map_bind, tauG]
  congr 1
  funext decided
  cases decided with
  | policy => simp [readK, mapClientG]
  | stopped => simp [readK, mapClientG]
  | value reply => simp [readK, mapClientG]
  | kem handle =>
    cases handle with
    | none => simp [readK, mapClientG]
    | some handle =>
      by_cases same : refused = some handle
      · simp [readK, mapClientG, same]
      · simp [readK, mapClientG, same, tauG]

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {n : Nat} {P E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- The initial explicit-transcript read preserves the same reached joint observer invariant. -/
theorem initial_joint_read_inv (transcript : List PqxdhDeploymentInterface.Entry)
    (refused : Option Nat) (request : Request) (before : ClientStateO n source P KemSK)
    (prior : JointInvO cfg.setup.hmac index before)
    (result : Option (Secret source KemSK) × ClientStateO n source P KemSK)
    (supported : result ∈ support ((stack (readT transcript refused) (wordO cfg index target) request).run before)) :
    JointInvO cfg.setup.hmac index result.2 := by
  obtain ⟨sc, sw⟩ := before
  rw [stack_apply, support_map] at supported
  obtain ⟨x, actual, rfl⟩ := supported
  have returned : x.1 ∈ support ((readT (ObsT := ObsO) transcript refused request).run sc) := by
    apply OracleComp.support_simulateQ_run'_subset (wordO cfg index target) _ sw
    rw [StateT.run'_eq, support_map]
    exact ⟨x, actual, rfl⟩
  obtain ⟨_ledger, roots, snapshots⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_fields transcript refused request sc x.1 returned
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

#guard_full_output_values readT_naturalG includes [readT, tauG, mapClientG]
#guard_full_output_values initial_joint_read_inv includes [readT, wordO, wordO_program_inv, wordO_program_grow, clientOrigins_append]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.readT_naturalG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.readT_naturalG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_joint_read_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_joint_read_inv
