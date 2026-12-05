-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootObservations
/-! The actual original post stage retains the same returned root observation through opening and installation; all other reached states remain the actual supported states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}
local notation "Observed" => List (Option CellService.Handle) × StateH n source P KemSK
local notation "Body" value => ((value × RegistrationNativeBeaconFrontend.State source) × EnvH) × Observed

/-- The whole original post stage keeps the actual observation list and private reference map under any same interpreted support. -/
theorem beacon_post_observations (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (cells : QueryImpl CellSpec ProbComp)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : Observed) (result : Body (RustM (Option Pqxdh.Bytes)))
    (supported : result ∈ support (simulateQ cells
      ((((beaconPostH setup wire index owner ready).run owners).run environment).run before))) :
    result.2.1 = before.1 ∧ result.2.2.1.1.roots = before.2.1.1.roots := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_post_stable
    setup wire index owner ready owners environment before result raw,
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_frame
      setup wire index owner ready owners environment before result raw).roots⟩

/-- SAME actual completed Entry and post witnesses retain the exact completed reference's returned handle without a caller observation premise. -/
theorem beacon_entry_post_last [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (wire : RegistrationNativeWire.Wire)
    (cells : QueryImpl CellSpec ProbComp) (rootIndex index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : Observed)
    (entry : Body (RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome))
    (result : Body (RustM (Option Pqxdh.Bytes)))
    (agreement : entry ∈ support (simulateQ cells
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime rootIndex)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run environment).run before)))
    (returned : entry.1.1.1 = .ok (.completed word (.beacon ready)))
    (post : result ∈ support (simulateQ cells
      ((((beaconPostH cfg.setup wire index owner (.ok (some ready))).run entry.1.1.2).run entry.1.2).run entry.2))) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last result.2.1 =
      some (result.2.2.1.1.roots ready.reference) := by
  have observed := beacon_entry_last cfg rootIndex exposed owner oneTime authenticated cells owners environment
    before entry word ready agreement returned
  obtain ⟨same, roots⟩ := beacon_post_observations cfg.setup wire cells index owner (.ok (some ready))
    entry.1.1.2 entry.1.2 entry.2 result post
  rw [same, roots]
  exact observed

/-- The supported actual opening and physical readiness produce ONE actual post result retaining that SAME incoming observation list. -/
theorem beacon_post_ready_observed_supported
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : Observed)
    (opened : Body (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) pqxdh.BeaconAborted)))
    (supported : opened ∈ support (simulateQ cells
      ((((openingInitialH setup wire ready).run owners).run environment).run before)))
    (returned : opened.1.1.1 = .ok (.Ok completed))
    (roster : physicalRosterH opened.2.2 = physicalRosterH before.2)
    (physical : (physicalRosterH before.2)[owner.worldOwner]? = some (.inactive .initSent)) :
    ∃ result : Body (RustM (Option Pqxdh.Bytes)),
      result ∈ support (simulateQ cells
        ((((beaconPostH setup wire index owner (.ok (some ready))).run owners).run environment).run before)) ∧
      result.1.1.1 = .ok (some (TranscriptAuthParts.absSlice completed.application)) ∧
      physicalRosterH result.2.2 = (physicalRosterH before.2).set owner.worldOwner (.established
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel) ∧
      result.2.1 = before.1 := by
  obtain ⟨result, post, reply, installed⟩ := beacon_post_ready_supported setup wire cells index owner ready completed
    owners environment before opened supported returned roster physical
  exact ⟨result, post, reply, installed,
    (beacon_post_observations setup wire cells index owner (.ok (some ready))
      owners environment before result post).1⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_observations
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_entry_post_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_entry_post_last
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_ready_observed_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_post_ready_observed_supported
