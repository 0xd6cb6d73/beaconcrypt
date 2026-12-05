-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenanceInvariant
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceInitial
/-! The stronger initial provenance invariant is initialized from the literal cold state and preserved by the same complete observer layer, without a caller invariant or empty-table promise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime StateH CellSpec cells wordH)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack Layer)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (cold)

/-- Literal initial metadata surrounds the same supplied native/P cold state and empty tag table. -/
def coldInitialO (before : RegistrationNativeKemServerState.State n source × P) : ClientStateOI n source P KemSK :=
  (initialClientGI, cold before, fun _ => none)

/-- The original cold joint facts and literal absent dispatch derive the stronger initial invariant internally. -/
theorem coldInitialO_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before : RegistrationNativeKemServerState.State n source × P) :
    InitialInvOI hmac index (coldInitialO (KemSK := KemSK) before) := by
  refine ⟨coldClientO_inv hmac index before, ?_⟩
  intro held found
  cases found

/-- Erasure keeps the exact original initial client metadata and the same native cold state. -/
theorem coldInitialO_erase (before : RegistrationNativeKemServerState.State n source × P) :
    eraseInitialO (coldInitialO (KemSK := KemSK) before) =
      (initialClientGI, cold (KemSK := KemSK) before) := rfl

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)

/-- The initial layer retains joint provenance and the source tag captured by the actual dispatch. -/
noncomputable def initialProvenanceLayer :
    Layer Combined CellSpec RootOutput (ClientStateOI n source P KemSK) (ByteStateOI n source P KemSK)
      (cells cfg) (initialTaggedClientB cfg rootIndex target bit) where
  implH := initialObserver cfg rootIndex target bit
  inv := InitialInvOI cfg.setup.hmac rootIndex
  proj := projectInitialO cfg
  preserves root query before prior result supported :=
    initial_query_inv cfg rootIndex target bit query before prior result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported)
  projects root query before prior :=
    (initialByteLayer cfg rootIndex target bit).projects root query before prior.1.word

/-- Literal startup supplies the invariant for the SAME complete observer-to-byte program run. -/
theorem initial_cold_byte (root : RootOutput) {Value : Type} (work : OracleComp Combined Value)
    (before : RegistrationNativeKemServerState.State n source × P) :
    Prod.map id (projectInitialO cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (initialObserver cfg rootIndex target bit) work).run (coldInitialO before)) =
      (simulateQ (initialTaggedClientB cfg rootIndex target bit root) work).run
        (projectInitialO cfg root (coldInitialO before)) :=
  (initialProvenanceLayer cfg rootIndex target bit).run root work (coldInitialO before)
    (coldInitialO_inv cfg.setup.hmac rootIndex before)

#guard_full_output_values coldInitialO_inv includes [coldClientO_inv]
#guard_full_output_values initialProvenanceLayer includes [initial_query_inv, initialByteLayer]
#guard_full_output_values initial_cold_byte includes [initialProvenanceLayer, coldInitialO_inv]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.coldInitialO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.coldInitialO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.coldInitialO_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.coldInitialO_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.coldInitialO_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.coldInitialO_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialProvenanceLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialProvenanceLayer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_cold_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initial_cold_byte
