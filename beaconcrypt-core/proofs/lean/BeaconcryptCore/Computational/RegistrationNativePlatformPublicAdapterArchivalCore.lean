-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative
/-! Erasing private source carriers and typed audit receipts preserves the same current mandatory-ML native execution and its exact classical archive. The projection uses existing local native dispatcher laws, not an assumed equality to the legacy deployment runtime. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error S A :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
open RegistrationNativePlatformPublicAdapterSourceEvents (Spec)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
abbrev State := (Native × P) × Archive

def project (before : RegistrationNativePlatformPublicAdapterArchivalNative.State (n := n) configuration created credential) :
    State (n := n) (KemSK := KemSK) (P := P) (source := source) := (before.1.1.1, before.2)

noncomputable def advance (before after : Native) (past : Archive) : Archive :=
  past ++ RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created before ++
    (RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created after ++
      RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral after)

noncomputable def interpreter : QueryImpl Spec
    (StateT (State (n := n) (KemSK := KemSK) (P := P) (source := source)) ProbComp) := fun selected before =>
  (fun result => (result.1, (result.2, advance created before.1.1 result.2.1 before.2))) <$>
    (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel (n := n) configuration created credential selected).run before.1

/-- Removing the private object carrier and typed audit retains each actual native callback, its entire platform state and the same archived classical values. -/
theorem query (selected : Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalNative.State (n := n) configuration created credential) :
    Prod.map id (project configuration created credential) <$>
      ((RegistrationNativePlatformPublicAdapterArchivalNative.interpreter configuration created credential selected).run before) =
    (interpreter configuration created credential selected).run (project configuration created credential before) := by
  have publicStep := RegistrationNativePlatformExtractedSdkPublic.query
    (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)
    (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential)
    (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential) selected before.1
  have erased := congrArg (fun computation => Prod.map id Prod.fst <$> computation) publicStep
  have same := erased.trans
    (RegistrationNativePlatformPublicAdapterAuditLowModel.native_query configuration created credential selected before.1.1)
  have joint := congrArg (fun computation =>
    (fun result : Spec.Range selected × (Native × P) =>
      (result.1, (result.2, advance created before.1.1.1.1 result.2.1 before.2))) <$> computation) same
  simpa only [RegistrationNativePlatformPublicAdapterArchivalNative.interpreter,
    RegistrationNativePlatformPublicAdapterArchivalNative.advance, interpreter, advance, project,
    StateT.run, Functor.map_map, RegistrationNativePlatformExtractedSdkPublic.project, Prod.map, id_eq] using joint

/-- Arbitrary adaptive clients keep their same current native state and exact chronological classical history after removing only object/audit witnesses. -/
theorem program {Value : Type} (work : OracleComp Spec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalNative.State (n := n) configuration created credential) :
    Prod.map id (project configuration created credential) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalNative.interpreter configuration created credential) work).run before =
    (simulateQ (interpreter configuration created credential) work).run (project configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (project configuration created credential)
    (query configuration created credential) work before

noncomputable def complete {Value : Type} (before : Native)
    (result : Value × State (n := n) (KemSK := KemSK) (P := P) (source := source)) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created before ++ result.2.2 ++
    RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created result.2.1.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Public reveal normalization forgets carrier/audit witnesses while retaining precisely the same earlier/current classical entries. -/
theorem complete_project {Value : Type}
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalNative.State (n := n) configuration created credential) :
    complete created before.1.1.1 (Prod.map id (project configuration created credential) result) =
      RegistrationNativePlatformPublicAdapterArchivalNative.complete configuration created credential before result := rfl

/-- The concrete post backend preserves actual terminal caches and external platform while normalizing only the pre-existing KEM analysis transcript. -/
def backend (before : State (n := n) (KemSK := KemSK) (P := P) (source := source)) :
    RegistrationNativePlatformSdkReification.Backend n KemSK × P :=
  RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent
    (RegistrationNativePlatformSdkReification.persistent before.1)

/-- Source first result, terminal backend/platform and normalized archival handoff equal the actual current native experiment with its classical accumulator; no source objects or audit witnesses reach the post client. -/
theorem source_post_view {Value : Type} (work : OracleComp Spec Value)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    (fun result => ((Prod.fst <$> result.1, (result.2.1, result.2.2.1)),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential before.1 before.2)) result))) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
        (RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration created credential before log) =
    (fun result => (((.ok result.1 : RustM Value), backend result.2),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose (complete created before.1.1.1 result))) <$>
      (simulateQ (interpreter configuration created credential) work).run (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log) := by
  have first := congrArg (fun computation => (fun observed =>
    ((Prod.fst <$> observed.1.1, observed.1.2), observed.2)) <$> computation)
    (RegistrationNativePlatformPublicAdapterArchivalNative.source_complete configuration created credential work before log)
  have second := congrArg (fun computation =>
    (fun result : Value × State (n := n) (KemSK := KemSK) (P := P) (source := source) =>
      (((.ok result.1 : RustM Value), backend result.2),
        RegistrationNativePlatformPublicAdapterArchivalCapture.disclose (complete created before.1.1.1 result))) <$> computation)
    (program configuration created credential work
      (before, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log))
  simp only [Functor.map_map] at first second
  have agree (result : Value × RegistrationNativePlatformPublicAdapterArchivalNative.State (n := n) configuration created credential) :
      ((Prod.fst <$> (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
          (result.1, RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential result.2.1.1 result.2.1.2)).1,
        (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
          (result.1, RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential result.2.1.1 result.2.1.2)).2),
        RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
          (RegistrationNativePlatformPublicAdapterArchivalNative.complete configuration created credential before result)) =
      (((.ok result.1 : RustM Value), backend (project configuration created credential result.2)),
        RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
          (complete created before.1.1.1 (Prod.map id (project configuration created credential) result))) := by
    rw [complete_project]
    change (((.ok result.1 : RustM Value),
      (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential result.2.1.1 result.2.1.2).backend), _) = _
    rw [RegistrationNativePlatformPublicAdapterArchivalNative.physical_backend configuration created credential result.2.1]
    rfl
  simp_rw [agree] at first
  exact first.trans second

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.complete_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.complete_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view
