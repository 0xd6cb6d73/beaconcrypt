-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenanceMaps
/-! The initial observer runs each original Word callback once and keeps source coordinates inside every captured root. Erasure retains the full handle client and Word state; byte projection retains all initial metadata, token tags and the original pin cache. -/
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

/-- Captured views contain the same handle and source tag pair as the actual token view. -/
abbrev ClientStateOI (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateGI RootO source KemSK × WordStateO n source P KemSK

/-- The byte marginal keeps all initial client fields, Word state, token tags and pin cache. -/
abbrev ByteStateOI (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateGI RootT source KemSK × (TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × RootCache)

/-- Erasure removes only observer coordinates and retains the complete reached handle carrier. -/
def eraseInitialO (before : ClientStateOI n source P KemSK) :
    StateGI Handle source KemSK × StateH n source P KemSK :=
  (mapStateGI Prod.fst before.1, before.2.1)

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)

/-- The original initial callbacks execute over the accepted world-free observer. -/
noncomputable def initialObserver : QueryImpl Combined
    (StateT (ClientStateOI n source P KemSK) (OracleComp CellSpec)) :=
  stack (initialG lastO (some target.2.val) bit) (wordO cfg index target)

/-- Production rendering changes only root coordinates and retains the same captured tags. -/
noncomputable def projectInitialO (root : RootOutput) (before : ClientStateOI n source P KemSK) :
    ByteStateOI n source P KemSK :=
  (mapStateGI (realizeRootO cfg.setup.source root) before.1, projectWordO cfg.setup.source root before.2)

/-- The byte interpreter is the original tagged Word wrapper under the same initial callbacks. -/
noncomputable def initialTaggedClientB (root : RootOutput) :
    QueryImpl Combined (StateT (ByteStateOI n source P KemSK) ProbComp) :=
  stack (initialG lastOf (some target.2.val) bit) (taggedWordB cfg index target root)

/-- Erasing the same adaptive observer run gives the complete original initial handle run. -/
theorem initialObserver_erase {Value : Type} (work : OracleComp Combined Value)
    (before : ClientStateOI n source P KemSK) :
    Prod.map id eraseInitialO <$> (simulateQ (initialObserver cfg index target bit) work).run before =
      (simulateQ (stack (initialG last (some target.2.val) bit) (wordH cfg index target)) work).run
        (eraseInitialO before) :=
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_realize
    (initialG last (some target.2.val) bit) (initialG lastO (some target.2.val) bit)
    (tauG Prod.fst Prod.fst) (mapStateGI Prod.fst)
    (fun query state => initialG_naturalG Prod.fst Prod.fst lastO last lastO_erase
      (some target.2.val) bit query state)
    (wordH cfg index target) (wordO cfg index target) Prod.fst
    (wordO_erase cfg index target) work before.1 before.2

/-- The original generic layer transports the same complete observer run to the tagged byte carrier. -/
noncomputable def initialByteLayer :
    Layer Combined CellSpec RootOutput (ClientStateOI n source P KemSK) (ByteStateOI n source P KemSK)
      (cells cfg) (initialTaggedClientB cfg index target bit) :=
  Layer.stacked (cells cfg)
    (initialG lastOf (some target.2.val) bit) (taggedWordB cfg index target)
    (initialG lastO (some target.2.val) bit) (wordO cfg index target)
    (fun root => tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root))
    (fun root => mapStateGI (realizeRootO cfg.setup.source root)) (projectWordO cfg.setup.source)
    (WordInvO cfg.setup.hmac index)
    (fun root query state => initialG_naturalG
      (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root)
      lastO lastOf (lastO_render cfg.setup.source root) (some target.2.val) bit query state)
    (fun root query state prior result supported => wordO_source_inv cfg index target query state prior result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported))
    (fun root query state prior result supported => wordO_program_inv cfg index target
      (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) query) state prior result
      (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg root) _ supported))
    (fun root query state prior => wordO_lift cfg index target root query state prior.original)

/-- Rendering the same adaptive observer run retains every byte-client field and the reached pin cache. -/
theorem initialObserver_byte (root : RootOutput) {Value : Type} (work : OracleComp Combined Value)
    (before : ClientStateOI n source P KemSK) (prior : WordInvO cfg.setup.hmac index before.2) :
    Prod.map id (projectInitialO cfg root) <$> simulateQ (cells cfg root)
      ((simulateQ (initialObserver cfg index target bit) work).run before) =
      (simulateQ (initialTaggedClientB cfg index target bit root) work).run (projectInitialO cfg root before) :=
  (initialByteLayer cfg index target bit).run root work before prior

#guard_full_output_values initialObserver_erase includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_realize, initialG_naturalG, wordO_erase]
#guard_full_output_values initialByteLayer includes [Layer.stacked, initialG_naturalG, wordO_lift]
#guard_full_output_values initialObserver_byte includes [initialByteLayer]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.ClientStateOI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.ClientStateOI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.ByteStateOI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.ByteStateOI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.eraseInitialO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.eraseInitialO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialObserver
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.projectInitialO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.projectInitialO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialTaggedClientB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialTaggedClientB
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialObserver_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialObserver_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialByteLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialByteLayer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialObserver_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialObserver_byte
