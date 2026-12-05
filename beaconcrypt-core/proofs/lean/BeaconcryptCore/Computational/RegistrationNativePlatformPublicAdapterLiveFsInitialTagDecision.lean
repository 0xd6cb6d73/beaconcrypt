-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleEvent
/-! The byte decision on the projected initial client retains every original freshness and correctness gate. This source factor forgets only fields unused by that decision. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (roster)
open RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource (initialBlocks)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

/-- Restore exactly the original four blocked byte values of the actual decoded captured root. -/
noncomputable def byteWitness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI RatchetChain source KemSK) :
    Option (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget) :=
  (witnessH crypto wire budget before).map fun held =>
    ⟨held.session, held.token, held.owner, held.root, initialBlocks crypto held.root⟩

/-- The projected decoder retains the same complete original byte witness, including its blocked values. -/
theorem byte_witness_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    byteWitness crypto wire budget (projI before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness crypto wire budget before := by
  rcases before with ⟨lowerState, selected, transcript, application, ordinal⟩
  cases selected with
  | none => rfl
  | some held =>
    simp only [byteWitness, witnessH, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness,
      projI, Option.map_some, Option.bind_eq_bind, Option.bind_some, dispatchI, sourceView, roster,
      List.length_map, Option.map_bind, Function.comp_def]
    congr 1
    funext root
    congr 1
    funext accepted
    congr 1
    funext publicKey
    congr 1
    funext creation
    by_cases ownerFits : creation < held.opening.beacons.length <;>
      by_cases acceptFits : accepted < budget.accept <;>
      by_cases creationFits : creation < budget.capacity <;>
      simp [ownerFits, acceptFits, creationFits]

open Classical in
/-- Original public J and both structural and byte freshness remain in the projected byte decision. -/
noncomputable def byteEligible (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI RatchetChain source KemSK) : Bool :=
  jH crypto.crypto wire before && decide (∃ held, byteWitness crypto wire budget before = some held ∧
    RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh held before.core.history)

open Classical in
/-- The exact byte outcome keeps stop, winning correctness, selected session and every original freshness gate. -/
noncomputable def byteDecision {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : StateGI RatchetChain source KemSK) : Bool :=
  !before.core.flag &&
    ((if winning then byteEligible crypto wire budget before && decide (guess value = bit)
      else byteEligible crypto wire budget before) &&
    decide (∃ held, byteWitness crypto wire budget before = some held ∧ held.session = target))

/-- This byte decision is exactly the original F41 decision on the same source execution projection. -/
theorem byte_decision_source {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    byteDecision crypto wire budget target winning guess bit value (projI before) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision crypto wire budget target winning guess bit value before := by
  simp only [byteDecision, byteEligible, byte_witness_source, jH_source,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEvent,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligibleCorrect,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligible]
  rfl

#guard_full_output_values byteWitness includes [witnessH, initialBlocks]
#guard_full_output_values byteEligible includes [jH, byteWitness]
#guard_full_output_values byteDecision includes [byteEligible, byteWitness]
#guard_full_output_values byte_decision_source includes [byte_witness_source, jH_source]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byteWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byteWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byte_witness_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byte_witness_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byteEligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byteEligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byteDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byteDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byte_decision_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.byte_decision_source
