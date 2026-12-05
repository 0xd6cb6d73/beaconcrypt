-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceJointLayer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! The same source constructor output initializes the observer with the original empty client, cold opaque Word state and all-none token coordinates. The joint invariant is derived internally, without a caller empty-table or initial-state equality premise. -/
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

def initialClientO : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG RootO source KemSK :=
  ⟨RegistrationNativeLedger.empty, fun _ => none, [], ⟨0, []⟩, false⟩

def coldClientO (before : RegistrationNativeKemServerState.State n source × P) : ClientStateO n source P KemSK :=
  (initialClientO, cold before, fun _ => none)

theorem coldClientO_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before : RegistrationNativeKemServerState.State n source × P) :
    JointInvO hmac index (coldClientO (KemSK := KemSK) before) := by
  have original := cold_origins (KemSK := KemSK) index before
  refine ⟨⟨cold_inv hmac before, original.1, original.2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro owner info found
    simp [coldClientO, initialClientO] at found
  · intro snapshot inside
    simp [coldClientO, initialClientO] at inside
  · intro owner info found
    simp [coldClientO, initialClientO] at found
  · intro snapshot inside
    simp [coldClientO, initialClientO] at inside

variable {E I R Value : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

noncomputable def initializedObserver (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    OracleComp CellSpec (Value × ClientStateO n source P KemSK) :=
  (simulateQ (clientO (initializedRuntime cfg ready.initial) index target cfg.setup.source.crypto
    ready.initial.public.serverKeyId bounds (some target.2.val)) (adversary ready.initial.public)).run
      (coldClientO (RegistrationNativeKemServerState.project ready.initial.state, previous))

theorem initializedObserver_inv (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (result : Value × ClientStateO n source P KemSK)
    (supported : result ∈ support (initializedObserver cfg index target bounds previous ready adversary)) :
    JointInvO cfg.setup.hmac index result.2 :=
  joint_program_inv (initializedRuntime cfg ready.initial) index target cfg.setup.source.crypto
    ready.initial.public.serverKeyId bounds (some target.2.val) (adversary ready.initial.public)
    (coldClientO (RegistrationNativeKemServerState.project ready.initial.state, previous))
    (coldClientO_inv cfg.setup.hmac index _) result supported

theorem initializedObserver_handle (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    Prod.map id eraseClientO <$> initializedObserver cfg index target bounds previous ready adversary =
      handleClient cfg index target bounds previous ready adversary :=
  clientO_erase (initializedRuntime cfg ready.initial) index target cfg.setup.source.crypto
    ready.initial.public.serverKeyId bounds (some target.2.val) (adversary ready.initial.public)
    (coldClientO (RegistrationNativeKemServerState.project ready.initial.state, previous))

#guard_full_output_values initializedObserver includes [clientO, wordO, initializedRuntime, coldClientO]
#guard_full_output_values initializedObserver excludes [renderNative, renderKernel,
  RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initialClientO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initialClientO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coldClientO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coldClientO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coldClientO_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coldClientO_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.initializedObserver_handle
