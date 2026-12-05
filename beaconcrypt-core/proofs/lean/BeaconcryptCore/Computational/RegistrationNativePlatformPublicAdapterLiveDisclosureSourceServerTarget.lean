-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTapeExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
/-! Each ordinary Server-send descriptor computes its authentication from the SAME consumed-source-session capture at its Build occurrence, then uses the actual pre-test native credential inventory. Current directional position changes only the input handle. No root-byte lookup, caller authority list or public test restriction is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceServerTarget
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
  | .owner _ => none
  | .peer _ => do
      let original ← RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.authentication configuration created credential snapshot
      let currentInput ← input configuration created credential snapshot
      pure { RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial setup created credential
        (native configuration created credential snapshot) original with input := currentInput }

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The target's authority/cutoff is computed by actual source occurrence lookup; its current input is fixed by the SAME stream's actual source sequence. -/
theorem lookup (snapshot : Snapshot (n := n) configuration created credential)
    (maintained : RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.Invariant configuration created credential snapshot.before)
    (identifier : U64) (route : snapshot.scope.handle = .peer identifier)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration created credential snapshot = some current) :
    ∃ origin handle original initial hashed descriptor,
      selected configuration created credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.authentication configuration created credential snapshot = some original ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry configuration created credential snapshot = some ⟨handle, some original.registration, some original⟩ ∧
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability original.registration.agreement application initial) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) snapshot.before.2.2 handle original ∧
      target configuration created credential snapshot = some descriptor ∧
      descriptor = { RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial setup created credential
        (native configuration created credential snapshot) original with input := sendInput origin.birth current.refined.control.send_sequence.val } ∧
      descriptor.authenticated = original.callback ∧
      current.refined.send_chain = chainOf setup.source id descriptor.input := by
  obtain ⟨origin, handle, original, initial, hashed, chosen, authentication, entry, kind, began, _root, linked, currentInput, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.lookup configuration created credential
      snapshot maintained identifier route current present
  let descriptor : Target source := { RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial setup created credential
    (native configuration created credential snapshot) original with input := sendInput origin.birth current.refined.control.send_sequence.val }
  exact ⟨origin, handle, original, initial, hashed, descriptor, chosen, authentication, entry, kind, began, linked,
    by simp [target, route, authentication, currentInput, descriptor], rfl, rfl, positioned⟩

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every historical live Server tested-send target in the literal cold original repeated-test/read run internally computes its SAME consumed-session Auth and complete actual credential inventory. -/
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
    ∃ origin handle original initial hashed descriptor,
      selected configuration ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.authentication configuration ready.initial.created ready.initial.credential snapshot = some original ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry configuration ready.initial.created ready.initial.credential snapshot = some ⟨handle, some original.registration, some original⟩ ∧
      origin.birth = .server initial hashed ∧
      (∃ control pin availability application,
        RegistrationAd.ServerAdmission control pin availability original.registration.agreement application initial) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) snapshot.before.2.2 handle original ∧
      target configuration ready.initial.created ready.initial.credential snapshot = some descriptor ∧
      descriptor = { RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial setup ready.initial.created ready.initial.credential
        (native configuration ready.initial.created ready.initial.credential snapshot) original with input := sendInput origin.birth current.refined.control.send_sequence.val } ∧
      descriptor.authenticated = original.callback ∧
      current.refined.send_chain = chainOf setup.source id descriptor.input := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthentication.initialized_tape configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work result supported
  exact lookup configuration ready.initial.created ready.initial.credential snapshot (maintained.2 snapshot recorded) peer route current present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceServerTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceServerTarget.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceServerTarget.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceServerTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceServerTarget.initialized
