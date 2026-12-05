-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
/-! The ordinary Beacon-send target is computed from its actual source initializer, current finite send counter and literal earlier Finish source ordinal. Its ML signing authorities include every matching actual credential in the same pre-test native state, including the immutable Server credential. There is no Ed-before-Finish signature gate. Actual signature-prefix/first-record continuation support is established separately below this descriptor. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconTarget
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (kernel selected input sendInput recordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target)
open RawCtxSourceChainHandles (chainOf)

noncomputable def native (snapshot : Snapshot (n := n) configuration created credential) : RegistrationNativeExperiment.State n KemSK source :=
  snapshot.before.1.1.1.1.1

noncomputable def target (snapshot : Snapshot (n := n) configuration created credential) : Option (Target source) :=
  match snapshot.scope.handle with
  | .peer _ => none
  | .owner _ => do
      let chosen ← selected configuration created credential snapshot
      match chosen.1.birth with
      | .server _ _ => none
      | .beacon initial completed => some (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.beacon setup credential
          (native configuration created credential snapshot) initial completed chosen.1.callback chosen.2.refined.control.send_sequence.val)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A live Beacon kernel fixes its descriptor from its own reached initializer/Finish occurrence and complete current source credential inventory, without a supplied authority list or root/position equation. -/
theorem lookup (snapshot : Snapshot (n := n) configuration created credential)
    (maintained : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential snapshot.before)
    (owner : Nat) (route : snapshot.scope.handle = .owner owner)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration created credential snapshot = some current) :
    ∃ origin initial completed descriptor,
      selected configuration created credential snapshot = some (origin, current) ∧
      origin.birth = .beacon initial completed ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.Linked (setup := setup) snapshot.before.2.2 owner origin ∧
      target configuration created credential snapshot = some descriptor ∧
      descriptor = RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.beacon setup credential
        (native configuration created credential snapshot) initial completed origin.callback current.refined.control.send_sequence.val ∧
      descriptor.authenticated = origin.callback ∧ descriptor.edAuthorities = [] ∧
      current.refined.send_chain = chainOf setup.source id descriptor.input := by
  have sourcePresent : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.beacon owner)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential snapshot.before.1)) = some current := by
    simpa only [kernel, recordOwner, route,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.basePhysical] using present
  obtain ⟨origin, recorded, ⟨initial, completed, kind⟩, linked, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.lookup configuration created credential snapshot.before maintained.2 owner current sourcePresent
  have chosen : selected configuration created credential snapshot = some (origin, current) := by
    simp [selected, present, recordOwner, route, recorded]
  let descriptor := RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.beacon setup credential
    (native configuration created credential snapshot) initial completed origin.callback current.refined.control.send_sequence.val
  refine ⟨origin, initial, completed, descriptor, chosen, kind, linked, ?_, rfl, rfl, rfl, ?_⟩
  · simp [target, route, chosen, kind, descriptor]
  · have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input setup.source origin.birth current positioned
    simpa only [descriptor, RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.beacon, kind] using actual

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every live historical Beacon tested send in the same literal initialized original O/P run computes its Finish authentication clock, empty Ed authority list and complete matching actual ML credential inventory from its own source birth. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.State (n := n) configuration ready.initial.created ready.initial.credential mode)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, [])))
    (snapshot : Snapshot (n := n) configuration ready.initial.created ready.initial.credential) (recorded : snapshot ∈ result.2.1.2.2)
    (owner : Nat) (route : snapshot.scope.handle = .owner owner)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration ready.initial.created ready.initial.credential snapshot = some current) :
    ∃ origin initial completed descriptor,
      selected configuration ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      origin.birth = .beacon initial completed ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.Linked (setup := setup) snapshot.before.2.2 owner origin ∧
      target configuration ready.initial.created ready.initial.credential snapshot = some descriptor ∧
      descriptor = RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconAuthorities.beacon setup ready.initial.credential
        (native configuration ready.initial.created ready.initial.credential snapshot) initial completed origin.callback current.refined.control.send_sequence.val ∧
      descriptor.authenticated = origin.callback ∧ descriptor.edAuthorities = [] ∧
      current.refined.send_chain = chainOf setup.source id descriptor.input := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution.initialized configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work result supported
  exact lookup configuration ready.initial.created ready.initial.credential snapshot (maintained.1.2 snapshot recorded) owner route current present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconTarget.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconTarget.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceBeaconTarget.initialized
