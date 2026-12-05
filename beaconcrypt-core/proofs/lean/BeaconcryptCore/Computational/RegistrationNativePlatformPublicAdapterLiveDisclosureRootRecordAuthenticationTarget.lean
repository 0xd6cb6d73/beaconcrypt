-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
/-! Each ordinary Server tested-send target computes its original authentication from the actual selected stream's Build occurrence and captured source handle/token. Equal roots, credentials and candidates do not choose this receipt. Missing kernels/entries remain absent and are not added to public test gates. Beacon-send authority uses its separate Finish/server-response occurrence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (kernel selected input sendInput recordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty)
open RawCtxSourceChainHandles (chainOf)

noncomputable def entry (snapshot : Snapshot (n := n) configuration created credential) :
    Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.Captured :=
  match snapshot.scope.handle with
  | .peer _ => do
      let chosen ← selected configuration created credential snapshot
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan snapshot.before.1.2).builds chosen.1.callback
  | .owner _ => none

noncomputable def authentication (snapshot : Snapshot (n := n) configuration created credential) :
    Option RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt := do
  let captured ← entry configuration created credential snapshot
  captured.authentication

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A live actual Server stream determines the same original authentication by occurrence lookup, and the actual current native sequence determines its source chain input. -/
theorem lookup (snapshot : Snapshot (n := n) configuration created credential)
    (maintained : RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.Invariant configuration created credential snapshot.before)
    (identifier : U64) (route : snapshot.scope.handle = .peer identifier)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration created credential snapshot = some current) :
    ∃ origin handle original initial hashed,
      selected configuration created credential snapshot = some (origin, current) ∧
      authentication configuration created credential snapshot = some original ∧
      entry configuration created credential snapshot = some ⟨handle, some original.registration, some original⟩ ∧
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability original.registration.agreement application initial) ∧
      origin.birth.root = original.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) snapshot.before.2.2 handle original ∧
      input configuration created credential snapshot = some (sendInput origin.birth current.refined.control.send_sequence.val) ∧
      current.refined.send_chain = chainOf setup.source id (sendInput origin.birth current.refined.control.send_sequence.val) := by
  have sourcePresent : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.serverPeer identifier)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential snapshot.before.1)) = some current := by
    simpa only [kernel, recordOwner, route,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.basePhysical] using present
  obtain ⟨origin, handle, original, initial, hashed, recorded, kind, began, root, linked, captured, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.lookup configuration created credential
      snapshot.before maintained identifier current sourcePresent
  have chosen : selected configuration created credential snapshot = some (origin, current) := by
    simp [selected, present, recordOwner, route, recorded]
  have capturedAt : entry configuration created credential snapshot = some ⟨handle, some original.registration, some original⟩ := by
    simp [entry, route, chosen, captured]
  refine ⟨origin, handle, original, initial, hashed, chosen, ?_, capturedAt, kind, began, root, linked, ?_, ?_⟩
  · simp [authentication, capturedAt]
  · simp only [input, chosen, Option.map_some]
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input setup.source origin.birth current positioned

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every historical ordinary Server test in the SAME initialized full public-tape source run computes its own exact original authentication occurrence and actual directional input, without a caller source/snapshot/root equation. -/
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
    (peer : U64) (route : snapshot.scope.handle = .peer peer)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration ready.initial.created ready.initial.credential snapshot = some current) :
    ∃ origin handle original initial hashed,
      selected configuration ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      authentication configuration ready.initial.created ready.initial.credential snapshot = some original ∧
      entry configuration ready.initial.created ready.initial.credential snapshot = some ⟨handle, some original.registration, some original⟩ ∧
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability original.registration.agreement application initial) ∧
      origin.birth.root = original.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) snapshot.before.2.2 handle original ∧
      input configuration ready.initial.created ready.initial.credential snapshot = some (sendInput origin.birth current.refined.control.send_sequence.val) ∧
      current.refined.send_chain = chainOf setup.source id (sendInput origin.birth current.refined.control.send_sequence.val) := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthentication.initialized_tape configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work result supported
  exact lookup configuration ready.initial.created ready.initial.credential snapshot (maintained.2 snapshot recorded) peer route current present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.initialized
