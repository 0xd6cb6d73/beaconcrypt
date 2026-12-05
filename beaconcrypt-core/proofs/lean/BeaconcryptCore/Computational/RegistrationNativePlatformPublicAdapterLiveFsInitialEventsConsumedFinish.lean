-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedCarrier
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
/-! Successful configured source Finish derives the root and complete installed kernel from its own physical authentication/agreement/record execution. All external state and the genuine source stage are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open RegistrationNativePlatformPackedState (pack pure_pack bind_pack)
variable {n : Nat} {I KemSK P E R Error Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "PhysicalM" => StateT (Backend n KemSK) (StateT P ProbComp)

open RawCtxSourceChainHandles
open RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep (body_success operation_none_kernel)
omit [FrameDispatchFallback.Operations] in
theorem finish_success_consumed (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) (input : Slice U8)
    (application : Pqxdh.Bytes) (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some application, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input)) :
    ∃ (self : beaconcrypt_public_wrapper.beacon.Beacon) (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon),
      before.beacons index = some self ∧
      FirstConsumed setup.source.crypto
        (chainOf setup.source id (.initialSecond (.root initial.agreement.root)))
        (chainOf setup.source id (.initialFirst (.root initial.agreement.root))) completed.kernel ∧
      backend.2.2 = before.backend.2.2 ++
        [RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage (.beaconFirstRecord initial (.ok (.Ok completed)))] ∧
      objects = {RegistrationNativePlatformPublicAdapterSourceRuntime.objects before with
        beacons := Function.update before.beacons index
          (some {self with
            identity_key_kid := completed.binding.assigned_key_id
            state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩})} := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation
    RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, map_pure, mem_support_pure_iff] at supported
    have impossible : (some application : Option Pqxdh.Bytes) = none :=
      congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst supported))
    cases impossible
  | some self =>
    simp only [selected, Functor.map_map, support_map] at supported
    obtain ⟨⟨⟨reply, backendAfter⟩, platformAfter, events⟩, called, same⟩ := supported
    cases reply with
    | fail error =>
      have impossible := congrArg Prod.fst same
      change RustM.fail error = RustM.ok (some application, objects) at impossible
      cases impossible
    | div =>
      have impossible := congrArg Prod.fst same
      change RustM.div = RustM.ok (some application, objects) at impossible
      cases impossible
    | ok word =>
      rcases word with ⟨optional, current⟩
      cases optional with
      | none =>
        have impossible := congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst same))
        change none = some application at impossible
        cases impossible
      | some plaintext =>
        have returned := RustM.ok.inj (congrArg Prod.fst same)
        have objectEq : RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterStore.beacon before index current
              (RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent (backendAfter, platformAfter, events))) = objects :=
          congrArg Prod.snd returned
        have eventsEq : events = backend.2.2 := congrArg (fun result => result.2.2.2) same
        obtain ⟨initial, completed, actual, _positioned, stageEq, stored, _bytes⟩ :=
          body_success configuration created RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input plaintext current
            before.backend.1 backendAfter before.backend.2.1 platformAfter before.backend.2.2 events called
        refine ⟨self, initial, completed, rfl, beacon_birth_consumed setup.source initial.agreement.root completed.kernel actual, eventsEq.symm.trans stageEq, ?_⟩
        rw [stored] at objectEq
        exact objectEq.symm

omit [FrameDispatchFallback.Operations] in
/-- Every actual normal Finish outcome preserves consumption for all existing Beacon objects and establishes it for its one new Beacon kernel. -/
theorem finish_objects_consumed (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) (index : Nat) (input : Slice U8)
    (application : Option Pqxdh.Bytes) (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (application, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input))
    (prior : BeaconObjects setup.source.crypto configuration.views
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    BeaconObjects setup.source.crypto configuration.views objects := by
  cases application with
  | none =>
    have kept := operation_none_kernel configuration created before index input objects backend supported
    intro owner kernel found
    apply prior owner kernel
    rw [← kept (.beacon owner)]
    exact found
  | some application =>
    obtain ⟨self, initial, completed, _selected, born, _stageEq, objectEq⟩ :=
      finish_success_consumed configuration created before index input application objects backend supported
    intro owner kernel found
    by_cases same : owner = index
    · subst owner
      rw [objectEq] at found
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, Function.update_self, Option.bind_some,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel] at found
      have kernelEq : completed.kernel = kernel := Option.some.inj found
      rw [← kernelEq]
      exact ⟨_, _, born⟩
    · apply prior owner kernel
      rw [objectEq] at found
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel,
        RegistrationNativePlatformPublicAdapterSourceRuntime.objects, Function.update_of_ne same] using found


#guard_full_output_values finish_success_consumed includes [RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.body_success, beacon_birth_consumed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.finish_success_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.finish_success_consumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.finish_objects_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.finish_objects_consumed
