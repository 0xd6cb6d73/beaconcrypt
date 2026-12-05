-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
/-! The actual maintained logged dispatcher transports registration root coverage and positions through each complete Build/Finish callback. Source support, opened/closed markers, actual stage roots and both maintained Carrier endpoints are obtained from the same supported callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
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


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (RecordedObjects RecordedWorld)
open RegistrationNativePlatformSdkReification (Backend)
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "SourceState" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev State := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

def Invariant (seed : Shadow) (before : State (n := n) configuration created credential) : Prop :=
  RecordedWorld setup (scan before.2 seed) before.1.1.1.1.server.world.world.1

/-- Literal source Build callback preservation derives its actual moved token, birth stage and returned root assignment internally. -/
theorem source_build (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before))
    (prior : RecordedObjects setup.source configuration.views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects setup.source configuration.views (scan backend.2.2 seed) objects := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback.callback setup.source configuration.views
    (.inl (.inr (.build handle payload))) _ before reply objects backend seed _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
    ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration first handle payload] at called
  cases answer with
  | none =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.build_none
      configuration first handle payload actualObjects next seed called held
  | some response =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.build
      configuration first handle payload response actualObjects next seed called held

/-- Literal source Finish callback preservation includes rejected and already-established calls as well as its own successful birth. -/
theorem source_finish (before : SourceState) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (seed : Shadow)
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before))
    (prior : RecordedObjects setup.source configuration.views (scan before.backend.2.2 seed)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    RecordedObjects setup.source configuration.views (scan backend.2.2 seed) objects := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback.callback setup.source configuration.views
    (.inl (.inr (.finish index input))) _ before reply objects backend seed _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  cases answer with
  | none =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.finish_none
      configuration created first index input actualObjects next seed called held
  | some application =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistration.finish
      configuration created first index input application actualObjects next seed called held

/-- Every supported actual maintained Build callback installs its own recorded source origin while retaining all earlier streams. -/
theorem build (before after : State (n := n) configuration created credential) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (seed : Shadow)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.build handle payload)))).run before))
    (prior : Invariant configuration created credential seed before) :
    Invariant configuration created credential seed after := by
  have old := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded
    setup configuration.view configuration.views created credential before.1.1.1 before.1.2.base (scan before.2 seed) prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before after reply supported
  have actual := source_build configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    handle payload reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend seed called old
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.native_recorded
    setup configuration.view configuration.views created credential after.1.1.1 after.1.2.base (scan after.2 seed) actual

/-- Every supported actual maintained Finish callback preserves recorded source origins and both complete directional kernel positions. -/
theorem finish (before after : State (n := n) configuration created credential) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (seed : Shadow)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.finish index input)))).run before))
    (prior : Invariant configuration created credential seed before) :
    Invariant configuration created credential seed after := by
  have old := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded
    setup configuration.view configuration.views created credential before.1.1.1 before.1.2.base (scan before.2 seed) prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before after reply supported
  have actual := source_finish configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    index input reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend seed called old
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.native_recorded
    setup configuration.view configuration.views created credential after.1.1.1 after.1.2.base (scan after.2 seed) actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.source_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.source_build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.source_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.source_finish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.finish
