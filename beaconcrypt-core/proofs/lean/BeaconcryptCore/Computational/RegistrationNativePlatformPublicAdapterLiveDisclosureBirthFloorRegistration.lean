-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuildStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCallback
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
/-! The maintained logged dispatcher preserves the Server birth counter floor through actual Build and Finish callbacks. Source support and both current Carrier endpoints are derived from the same supported callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild (SourceFloor)
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld (WorldFloor)
open RegistrationNativePlatformSdkReification (Backend)
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "SourceState" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev State := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

def Invariant (before : State (n := n) configuration created credential) : Prop :=
  WorldFloor 1 before.1.1.1.1.server.world.world.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem callback (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (operation : SourceState → ProbComp (RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)))
    (before : SourceState) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (objects : Objects) (backend : Backend n KemSK × (P × Log))
    (keeps : ∀ first answer actualObjects next,
      (.ok (answer, actualObjects), next) ∈ support (operation first) →
      SourceFloor configuration.views 1 first.server → SourceFloor configuration.views 1 actualObjects.server)
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterSourceEvents.callback query operation before))
    (prior : SourceFloor configuration.views 1 before.server) :
    SourceFloor configuration.views 1 objects.server := by
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (reply, objects) := congrArg Prod.fst same
  rw [wordEq] at called
  exact keeps _ reply objects currentBackend called prior

omit [FrameDispatchFallback.Operations] in
/-- Actual normal Finish only replaces the selected Beacon; the source Server is retained exactly. -/
theorem finish_server (before : SourceState) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects) (backend : Backend n KemSK × (P × Log))
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input)) :
    objects.server = before.server := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation
    RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, map_pure, mem_support_pure_iff] at supported
    have fields := RustM.ok.inj (congrArg Prod.fst supported)
    exact congrArg (fun value => value.2.server) fields
  | some self =>
    simp only [selected, Functor.map_map, support_map] at supported
    obtain ⟨⟨⟨word, primitive⟩, previous, events⟩, _called, same⟩ := supported
    cases word with
    | fail error =>
      have impossible := congrArg Prod.fst same
      change RustM.fail error = RustM.ok (reply, objects) at impossible
      cases impossible
    | div =>
      have impossible := congrArg Prod.fst same
      change RustM.div = RustM.ok (reply, objects) at impossible
      cases impossible
    | ok word =>
      have fields := RustM.ok.inj (congrArg Prod.fst same)
      exact (congrArg (fun value => value.2.server) fields).symm

/-- The literal Build callback derives the Server floor from the actual successful source birth and installation. -/
theorem source_build (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log))
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before))
    (prior : SourceFloor configuration.views 1 before.server) :
    SourceFloor configuration.views 1 objects.server := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply callback configuration (.inl (.inr (.build handle payload))) _ before reply objects backend _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
    ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration first handle payload] at called
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuildStep.operation
    configuration first handle payload answer actualObjects next called held

/-- The literal complete Finish callback retains every Server peer counter, irrespective of its application result. -/
theorem source_finish (before : SourceState) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects) (backend : Backend n KemSK × (P × Log))
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before))
    (prior : SourceFloor configuration.views 1 before.server) :
    SourceFloor configuration.views 1 objects.server := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply callback configuration (.inl (.inr (.finish index input))) _ before reply objects backend _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  rw [finish_server configuration created first index input answer actualObjects next called]
  exact held

/-- Every supported maintained Build callback retains the Server floor through its actual source installation. -/
theorem build (before after : State (n := n) configuration created credential) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.build handle payload)))).run before))
    (prior : Invariant configuration created credential before) :
    Invariant configuration created credential after := by
  have old := RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.source_floor
    setup configuration.view configuration.views created credential before.1.1.1 before.1.2.base 1 prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before after reply supported
  have actual := source_build configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    handle payload reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend called old
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.native_floor
    setup configuration.view configuration.views created credential after.1.1.1 after.1.2.base 1 actual

/-- Every supported maintained Finish callback retains the exact source Server and its counter floor. -/
theorem finish (before after : State (n := n) configuration created credential) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.finish index input)))).run before))
    (prior : Invariant configuration created credential before) :
    Invariant configuration created credential after := by
  have old := RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.source_floor
    setup configuration.view configuration.views created credential before.1.1.1 before.1.2.base 1 prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before after reply supported
  have actual := source_finish configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    index input reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend called old
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.native_floor
    setup configuration.view configuration.views created credential after.1.1.1 after.1.2.base 1 actual

/-- Every supported original callback preserves the Server birth floor, deriving each installer or ordinary-source transition internally. -/
theorem query (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before)) :
    Invariant configuration created credential after := by
  cases selected with
  | inr refused =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
      configuration created credential (.inr refused) trivial before after reply 1 prior supported
  | inl selected => cases selected with
    | inl coin =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
        configuration created credential (.inl (.inl coin)) trivial before after reply 1 prior supported
    | inr command => cases command with
      | build handle payload => exact build configuration created credential before after handle payload reply supported prior
      | finish owner bytes => exact finish configuration created credential before after owner bytes reply supported prior
      | create edPin mlPin keyId =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.create edPin mlPin keyId))) trivial before after reply 1 prior supported
      | bundle owner =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.bundle owner))) trivial before after reply 1 prior supported
      | accept packet =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.accept packet))) trivial before after reply 1 prior supported
      | hmac key message =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.hmac key message))) trivial before after reply 1 prior supported
      | hash bytes =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.hash bytes))) trivial before after reply 1 prior supported
      | serverSend key bytes =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.serverSend key bytes))) trivial before after reply 1 prior supported
      | serverRaw bytes =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.serverRaw bytes))) trivial before after reply 1 prior supported
      | beaconSend owner bytes =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.beaconSend owner bytes))) trivial before after reply 1 prior supported
      | beaconRaw owner bytes =>
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.native_step
          configuration created credential (.inl (.inr (.beaconRaw owner bytes))) trivial before after reply 1 prior supported


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.finish_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.finish_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.source_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.source_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.source_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.source_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.query
