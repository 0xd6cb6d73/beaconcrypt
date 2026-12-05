-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalDispatcher
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal
/-! The actual configured SDK common-packet handler carries its exact chronological classical capture. Field values come from internally maintained ownership, and normal Rust replies come from the existing locally proved TotalStep contracts. No caller whole-run or legacy-runtime equality is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative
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


open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive capture fields ephemeral)
open RegistrationNativePlatformPublicAdapterSourceEvents (Spec)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "PublicState" => RegistrationNativePlatformExtractedSdkPublic.State Private
local notation "sdkPhysical" => RegistrationNativePlatformPublicAdapterAuditLowModel.physical (n := n) configuration created credential
local notation "sdkHandler" => RegistrationNativePlatformExtractedSdkPublic.handler Private
  (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential)
  (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential)

abbrev State := PublicState × Archive

noncomputable def physical (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P × Archive) :=
  {sdkPhysical before.1.1 before.1.2 with backend :=
    ((sdkPhysical before.1.1 before.1.2).backend.1, ((sdkPhysical before.1.1 before.1.2).backend.2, before.2))}

noncomputable def advance (before after : PublicState) (past : Archive) : Archive :=
  past ++ RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created before.1.1.1 ++
    (RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created after.1.1.1 ++
      RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral after.1.1.1)

noncomputable def interpreter : QueryImpl Spec (StateT (State (n := n) configuration created credential) ProbComp) :=
  fun selected before => (fun result =>
    (result.1, (result.2, advance configuration created credential before.1 result.2 before.2))) <$>
      (sdkHandler selected).run before.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The post phase starts from the actual terminal backend and platform, with only the existing analysis KEM transcript normalized. -/
theorem physical_backend (before : PublicState) :
    (sdkPhysical before.1 before.2).backend =
      RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent
        (RegistrationNativePlatformSdkReification.persistent before.1.1) := by
  exact congrArg RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent before.2.base.backend

/-- One annotated actual common-packet step is the same folded current source callback, jointly over its returned value, complete physical state and classical capture. -/
theorem query (selected : Spec.Domain) (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      ((interpreter configuration created credential selected).run before) =
    run (RegistrationNativePlatformPublicAdapterArchivalDispatcher.interpreter configuration created selected)
      (physical configuration created credential before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterArchivalSourceFold.run_query]
  have original := RegistrationNativePlatformPublicAdapterDispatcher.query configuration created credential selected before.1
  change _ = (fun result => (result.1, (result.2.1, (result.2.2,
    RegistrationNativePlatformPublicAdapterArchivalSourceFold.advance configuration.view selected
      (physical configuration created credential before) result)))) <$>
      run (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created selected)
        (sdkPhysical before.1.1 before.1.2)
  rw [← original]
  simp only [interpreter, StateT.run, Functor.map_map]
  congr 1
  funext result
  simp only [embed, physical, RegistrationNativePlatformPublicAdapterArchivalSourceFold.advance,
    RegistrationNativePlatformPublicAdapterArchivalCapture.event]
  congr 3
  change advance configuration created credential before.1 result.2 before.2 =
    before.2 ++ fields configuration.view
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical before.1.1 before.1.2)) ++
    (fields configuration.view
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical result.2.1 result.2.2)) ++
      ephemeral (sdkPhysical result.2.1 result.2.2).backend.1)
  rw [RegistrationNativePlatformPublicAdapterArchivalNormal.physical_fields configuration created credential before.1,
    RegistrationNativePlatformPublicAdapterArchivalNormal.physical_fields configuration created credential result.2,
    RegistrationNativePlatformPublicAdapterArchivalNormal.physical_ephemeral configuration created credential result.2]
  rfl

/-- The actual joint source/native law holds through arbitrary adaptive clients, with the complete classical accumulator threaded privately. -/
theorem program {Value : Type} (work : OracleComp Spec Value)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (interpreter configuration created credential) work).run before =
    run (simulateQ (RegistrationNativePlatformPublicAdapterArchivalDispatcher.interpreter configuration created) work)
      (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program
    (interpreter configuration created credential)
    (RegistrationNativePlatformPublicAdapterArchivalDispatcher.interpreter configuration created)
    (physical configuration created credential) (query configuration created credential) work before

/-- The archive of the same literal current source execution is exactly the internally annotated common-packet execution; only the source observation log is folded. -/
theorem source_run {Value : Type} (work : OracleComp Spec Value) (before : PublicState)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    RegistrationNativePlatformPublicAdapterArchivalSourceFold.outcome configuration.view <$>
      run (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
        (RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration created credential before log) =
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (interpreter configuration created credential) work).run (before, capture configuration.view log) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalDispatcher.program]
  exact (program configuration created credential work (before, capture configuration.view log)).symm

noncomputable def complete {Value : Type} (before : PublicState)
    (result : Value × State (n := n) configuration created credential) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created before.1.1.1 ++ result.2.2 ++
    RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created result.2.1.1.1.1

/-- The public normalized reveal, first result and actual terminal backend are one exact marginal of that same source run. No callback timing, duplicate multiplicity, source object or private ledger is added to the reveal. -/
theorem source_complete {Value : Type} (work : OracleComp Spec Value) (before : PublicState)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical before.1 before.2)) result))) <$>
      run (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
        (RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration created credential before log) =
    (fun result => (embed (result.1, sdkPhysical result.2.1.1 result.2.1.2),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose (complete configuration created credential before result))) <$>
      (simulateQ (interpreter configuration created credential) work).run (before, capture configuration.view log) := by
  let observe (result : RustM (Value × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK × (P × Archive))) :=
    ((result.1, (result.2.1, result.2.2.1)),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (fields configuration.view (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical before.1 before.2)) ++
          result.2.2.2 ++ match result.1 with
            | .ok (_, objects) => fields configuration.view objects
            | .fail _ | .div => []))
  have observed (result : Value × State (n := n) configuration created credential) :
      observe (embed (result.1, physical configuration created credential result.2)) =
      (embed (result.1, sdkPhysical result.2.1.1 result.2.1.2),
        RegistrationNativePlatformPublicAdapterArchivalCapture.disclose (complete configuration created credential before result)) := by
    change (embed (result.1, sdkPhysical result.2.1.1 result.2.1.2),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (fields configuration.view (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical before.1 before.2)) ++
          result.2.2 ++ fields configuration.view
            (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical result.2.1.1 result.2.1.2)))) = _
    rw [RegistrationNativePlatformPublicAdapterArchivalNormal.physical_fields configuration created credential before,
      RegistrationNativePlatformPublicAdapterArchivalNormal.physical_fields configuration created credential result.2.1]
    rfl
  have actual_observed (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P Value) :
      observe (RegistrationNativePlatformPublicAdapterArchivalSourceFold.outcome configuration.view result) =
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
        RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
          (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view
            (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (sdkPhysical before.1 before.2)) result)) := by
    rcases result with ⟨reply, after⟩
    cases reply with
    | fail error | div => rfl
    | ok pair => rcases pair with ⟨value, objects⟩; rfl
  have same := congrArg (fun computation => observe <$> computation)
    (source_run configuration created credential work before log)
  simp only [Functor.map_map] at same
  simp_rw [actual_observed, observed] at same
  exact same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.physical_backend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.physical_backend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.source_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.source_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.source_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNative.source_complete
