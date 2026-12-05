-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceRoot
import BeaconcryptCore.Computational.FullOutputValidationValueGuards

/-! The deterministic initial-payload witness uses the original physical LDInitialExecution output: selected dispatch, exact source ordinal, unique actual Build opening, its private pool and retained token root. The source companion projects forward to that entire physical execution and supplies exact frozen owner/handle and root-demand receipts internally. The final freshness event and adaptive receiver consumed-index proof belong to F-WP39. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P Value : Type} {source : RegistrationNativeMldsa.Source}

/-- The unchanged complete physical output of the initial-payload challenge and live-read execution. -/
abbrev Output (n : Nat) (source : RegistrationNativeMldsa.Source) (KemSK R P Value : Type) :=
  RustM (Value × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
    (RegistrationNativePlatformSdkReification.Backend n KemSK ×
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Platform
        (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))

/-- Read the challenged session, genuine source KEM row and exact initial byte blocks from the original physical outcome. Failure uses the same retained pre-Build snapshot. -/
noncomputable def witness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) : Option (Witness budget) :=
  decode crypto wire budget
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1)
    output.2.2.2 (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sourcePrefix output.2.2.1)

/-- Every returned original-output witness has exactly its selected physical opening and frozen token selectors. -/
theorem witness_receipt (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) :
    Nonempty (Decoded crypto wire budget
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1)
      output.2.2.2 (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sourcePrefix output.2.2.1) w) :=
  decode_receipt crypto wire budget _ _ _ w found

/-- The initial byte freshness list contains precisely the reached root, both initial halves and initial record key. -/
theorem witness_blocked (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) : w.blocked = initialBlocks crypto w.root :=
  (Classical.choice (witness_receipt crypto wire budget output w found)).blocked

section Joined
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {I E Error : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The witness on the exact forward-projected physical output is the same deterministic decoder used by the same-run root and owner receipts. -/
theorem witness_joined (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (value : Value)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential) :
    witness crypto wire budget (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (value,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.physical configuration created credential
        (toClock configuration created credential before))) =
      decode crypto wire budget before.1.2.1.initial before.1.2.1.clock before.1.1.1.2 := rfl

end Joined

#guard_full_output_values witness includes [decode, openingAt, RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, initialBlocks]
#guard_full_output_values initialized_physical includes [initialized_joined, joined_program, joined_query, ledger_query, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program]
#guard_full_output_values initialized_decoded_row includes [decode_receipt, initialized_opening, RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.frozen_owner_row, physical_pool]
#guard_full_output_values initialized_decoded_root includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.eligible_witness, decode_receipt]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_joined
