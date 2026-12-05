-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
/-! Every tested send of the original ordinary record mode/read profile has its own maintained current source kernel, birth-relative chain input and role-specific original root occurrence. The proof applies to every retained test snapshot in the full same-bit ledger, with literal public Finish observations. Whether a selected send reaches its material callback rather than exhausting, and its semantic freshness/security bound, remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget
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
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (kernel selected input sendInput Associated)
open RawCtxSourceChainHandles (chainOf)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every original initialized repeated-test occurrence with an available source kernel retains its exact public alternatives, same actual directional position and original role-specific root association. No source run, snapshot, kernel or root equation is supplied. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (snapshot : Snapshot (n := n) configuration ready.initial.created ready.initial.credential) (recorded : snapshot ∈ result.2.2.2)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration ready.initial.created ready.initial.credential snapshot = some current) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Valid configuration ready.initial.created ready.initial.credential snapshot ∧
    ∃ origin,
      selected configuration ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      Associated configuration ready.initial.created ready.initial.credential snapshot origin ∧
      input configuration ready.initial.created ready.initial.credential snapshot =
        some (sendInput origin.birth current.refined.control.send_sequence.val) ∧
      current.refined.send_chain = chainOf setup.source id (sendInput origin.birth current.refined.control.send_sequence.val) := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.initialized configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work result supported
  obtain ⟨origin, chosen, associated, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.lookup
    configuration ready.initial.created ready.initial.credential snapshot (maintained.1.2 snapshot recorded) current present
  exact ⟨maintained.2 snapshot recorded, origin, chosen, associated,
    by simp only [input, chosen, Option.map_some],
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input setup.source origin.birth current positioned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget.initialized
