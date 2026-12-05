-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates
import BeaconcryptCore.Computational.RegistrationNativePlatformSelectiveEntropyStartup
/-! Plaintext operands of the actual selective reference program come only from original public/test inputs or admitted fresh sampling. Source effects and stateful capacity reservation cannot add record sends. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformSelectivePlaintextPredicates
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformSelectiveEntropyEnvironment (State)
open RegistrationNativePlaintextPredicates
open RegistrationNativePlatformPublicAdapterPlaintextBudgets (InputBound)
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable {n : Nat} {I KemSK ProviderState Platform E Secret Reader Response Value : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

/-- The whole actual selective reference program preserves the source-derived message-size certificate with its genuine startup and all reached platform/private states. -/
theorem referenceProgram_worldBound (maximum : Nat)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (previous : Platform) (privateBefore : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (freshCap : bounds.max ≤ maximum)
    (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (bounded : ∀ publication, (adversary publication).AllQueriesSatisfy (InputBound maximum)) :
    (RegistrationNativePlatformSelectiveEntropyStartup.referenceProgram setup checks wire source seed scalar candidate provider
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      ensureInit identityIndex serverKeyId previous privateBefore bounds mode adversary).AllQueriesSatisfy (WorldBound maximum) := by
  unfold RegistrationNativePlatformSelectiveEntropyStartup.referenceProgram
  refine allQueriesSatisfy_bind (RegistrationNativePlatformGatedPlaintextPredicates.start_worldBound maximum _ _ _ _ _ _) ?_
  intro born
  cases born with
  | none => trivial
  | some born =>
      exact RegistrationNativePlatformGatedPlaintextPredicates.program_worldBound maximum _ _ _ _ _ _ freshCap _ _ _ _ (bounded _)
end BeaconcryptCore.Computational.RegistrationNativePlatformSelectivePlaintextPredicates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformSelectivePlaintextPredicates.referenceProgram_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformSelectivePlaintextPredicates.referenceProgram_worldBound
