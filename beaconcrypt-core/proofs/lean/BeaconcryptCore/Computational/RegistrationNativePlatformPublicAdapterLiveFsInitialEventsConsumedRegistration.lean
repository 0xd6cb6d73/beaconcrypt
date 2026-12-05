-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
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


open RegistrationNativePlatformSdkReification (Backend)
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "SourceState" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem callback_zero (query : RegistrationNativePlatformPublicAdapterSourceEvents.Spec.Domain)
    (operation : SourceState → ProbComp (RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterSourceEvents.Spec.Range query)))
    (before : SourceState) (reply : RegistrationNativePlatformPublicAdapterSourceEvents.Spec.Range query)
    (objects : Objects) (backend : Backend n KemSK × (P × Log))
    (keeps : ∀ (first : SourceState) (answer : RegistrationNativePlatformPublicAdapterSourceEvents.Spec.Range query)
      (actualObjects : Objects) (next : Backend n KemSK × (P × Log)),
      (.ok (answer, actualObjects), next) ∈ support (operation first) →
      BeaconObjects setup.source.crypto configuration.views (RegistrationNativePlatformPublicAdapterSourceRuntime.objects first) →
      BeaconObjects setup.source.crypto configuration.views actualObjects)
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterSourceEvents.callback query operation before))
    (prior : BeaconObjects setup.source.crypto configuration.views
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    BeaconObjects setup.source.crypto configuration.views objects := by
  let opened := RegistrationNativePlatformPublicAdapterSourceEvents.append before
    (.opened query (RegistrationNativePlatformPublicAdapterSourceEvents.store before))
  have initial : BeaconObjects setup.source.crypto configuration.views
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects opened) := prior
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (reply, objects) := congrArg Prod.fst same
  rw [wordEq] at called
  exact keeps opened reply objects currentBackend called initial

/-- A literal source Build frames every Beacon kernel, independently of publication success. -/
theorem source_build_zero (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log))
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before))
    (prior : BeaconObjects setup.source.crypto configuration.views
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    BeaconObjects setup.source.crypto configuration.views objects := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply callback_zero configuration (.inl (.inr (.build handle payload))) _ before reply objects backend _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
    ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration first handle payload] at called
  have same := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation
    configuration first handle payload answer actualObjects next called
  intro owner kernel found
  apply held owner kernel
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel,
    RegistrationNativePlatformPublicAdapterSourceRuntime.objects, same] using found

/-- A literal source Finish carries the actual completed birth or its exact kernel-preserving refusal. -/
theorem source_finish_zero (before : SourceState) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects) (backend : Backend n KemSK × (P × Log))
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before))
    (prior : BeaconObjects setup.source.crypto configuration.views
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    BeaconObjects setup.source.crypto configuration.views objects := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply callback_zero configuration (.inl (.inr (.finish index input))) _ before reply objects backend _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  exact finish_objects_consumed configuration created first index input answer actualObjects next called held


/-- Internal maintained logged state property. -/
abbrev LoggedConsumed (before : Base) : Prop :=
  BeaconWorld setup.source.crypto before.1.1.1.1.server.world.world.1

/-- The maintained Build callback transports the same actual source preservation through its two Carrier endpoints. -/
theorem logged_build_zero (before after : Base) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.build handle payload)))).run before))
    (prior : LoggedConsumed configuration created credential before) :
    LoggedConsumed configuration created credential after := by
  have old := carrier_source_consumed setup configuration.view configuration.views created credential
    before.1.1.1 before.1.2.base prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before after reply supported
  have actual := source_build_zero configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    handle payload reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend called old
  exact carrier_native_consumed setup configuration.view configuration.views created credential
    after.1.1.1 after.1.2.base actual

/-- The maintained Finish callback derives its consumed birth through the same supported physical callback and Carrier. -/
theorem logged_finish_zero (before after : Base) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.finish index input)))).run before))
    (prior : LoggedConsumed configuration created credential before) :
    LoggedConsumed configuration created credential after := by
  have old := carrier_source_consumed setup configuration.view configuration.views created credential
    before.1.1.1 before.1.2.base prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before after reply supported
  have actual := source_finish_zero configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    index input reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend called old
  exact carrier_native_consumed setup configuration.view configuration.views created credential
    after.1.1.1 after.1.2.base actual

#guard_full_output_values logged_finish_zero includes [finish_success_consumed, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source, carrier_source_consumed, carrier_native_consumed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.source_build_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.source_build_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.source_finish_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.source_finish_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.LoggedConsumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.LoggedConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_build_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_build_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_finish_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.logged_finish_zero
