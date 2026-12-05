-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity
import BeaconcryptCore.Computational.RawCtxSourceLineagePositions
/-! The private candidate input of every reached test send is constructed from that occurrence's actual source kernel and recorded birth. The public test handle resolves its actual owner; the current native sequence chooses its finite source chain handle. Original authenticated root occurrences are retained, with separate Accept/Init versus Finish/server-response associations for the two roles. This source target assignment does not establish semantic freshness, authority completeness or the final multi-test cryptographic bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot State Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin Birth scan empty)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RawCtxSourceChainHandles (Chain chainOf)
open ratchet (RatchetChain)

-- Public role handles and the source/internal World indices remain separate fields.
def recordOwner : PqxdhDeploymentInterface.Handle → RecordOwner
  | .peer identifier => .serverPeer identifier
  | .owner index => .beacon index

def sendOrigin (birth : Birth) : Chain RatchetChain :=
  match birth with
  | .server _ _ => .initialFirst (.root birth.root)
  | .beacon _ _ => .initialSecond (.root birth.root)

def sendInput (birth : Birth) (position : Nat) : Chain RatchetChain :=
  RawCtxSourceLineagePositions.inputAt (sendOrigin birth) position

noncomputable def kernel (snapshot : Snapshot (n := n) configuration created credential) :
    Option ratchet.concrete.ConcreteRatchetKernel :=
  RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (recordOwner snapshot.scope.handle)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects configuration created credential snapshot.before)

noncomputable def selected (snapshot : Snapshot (n := n) configuration created credential) :
    Option (Origin × ratchet.concrete.ConcreteRatchetKernel) := do
  let current ← kernel configuration created credential snapshot
  let origin ← (scan snapshot.before.1.2 empty).roots (recordOwner snapshot.scope.handle)
  pure (origin, current)

noncomputable def input (snapshot : Snapshot (n := n) configuration created credential) : Option (Chain RatchetChain) :=
  (selected configuration created credential snapshot).map fun actual =>
    sendInput actual.1.birth actual.2.refined.control.send_sequence.val

noncomputable def Associated (snapshot : Snapshot (n := n) configuration created credential) (origin : Origin) : Prop :=
  match snapshot.scope.handle with
  | .peer _ => ∃ handle authentication,
      (∃ initial completed, origin.birth = .server initial completed) ∧
      origin.birth.root = authentication.registration.agreement.root ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) snapshot.before.2.2 handle authentication
  | .owner index =>
      (∃ initial completed, origin.birth = .beacon initial completed) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.Linked (setup := setup) snapshot.before.2.2 index origin

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every available selected source kernel recovers its actual recorded birth and original root occurrence, with no supplied root/kernel interpretation equation. -/
theorem lookup (snapshot : Snapshot (n := n) configuration created credential)
    (maintained : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential snapshot.before)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration created credential snapshot = some current) :
    ∃ origin, selected configuration created credential snapshot = some (origin, current) ∧
      Associated configuration created credential snapshot origin ∧
      RawCtxPositionedOwner.Positioned setup.source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 current := by
  cases route : snapshot.scope.handle with
  | peer identifier =>
    have sourcePresent : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.serverPeer identifier)
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential snapshot.before.1)) = some current := by
      simpa only [kernel, recordOwner, route,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.basePhysical] using present
    obtain ⟨origin, handle, authentication, recorded, kind, root, linked, positioned⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup configuration created credential snapshot.before maintained.1 identifier current sourcePresent
    refine ⟨origin, ?_, ?_, positioned⟩
    · simp [selected, present, recordOwner, route, recorded]
    · simp only [Associated, route]
      exact ⟨handle, authentication, kind, root, linked⟩
  | owner index =>
    have sourcePresent : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views (.beacon index)
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential snapshot.before.1)) = some current := by
      simpa only [kernel, recordOwner, route,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.basePhysical] using present
    obtain ⟨origin, recorded, kind, linked, positioned⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.lookup configuration created credential snapshot.before maintained.2 index current sourcePresent
    refine ⟨origin, ?_, ?_, positioned⟩
    · simp [selected, present, recordOwner, route, recorded]
    · simp only [Associated, route]
      exact ⟨kind, linked⟩

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations]
  [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- The actual native send counter selects exactly its source chain input in either role, including arbitrary nonfirst positions and every byte alias. -/
theorem positioned_input (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (positioned : RawCtxPositionedOwner.Positioned crypto.crypto
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins crypto birth).1
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins crypto birth).2 current) :
    current.refined.send_chain = chainOf crypto id (sendInput birth current.refined.control.send_sequence.val) := by
  have actual := (RawCtxPositionedOwner.positioned_chains crypto.crypto _ _ current positioned).1
  cases birth <;>
    simpa only [sendInput, sendOrigin, RawCtxSourceLineagePositions.chain_position,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins] using actual

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every initialized test occurrence with a live source kernel supplies its own current chain input and original role-specific root association. Missing kernels remain unavailable. Whether the actual send reaches derivation rather than sequence exhaustion is a separate callback cut. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, [])))
    (snapshot : Snapshot (n := n) configuration ready.initial.created ready.initial.credential) (recorded : snapshot ∈ result.2.2)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (present : kernel configuration ready.initial.created ready.initial.credential snapshot = some current) :
    ∃ origin,
      selected configuration ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      Associated configuration ready.initial.created ready.initial.credential snapshot origin ∧
      input configuration ready.initial.created ready.initial.credential snapshot =
        some (sendInput origin.birth current.refined.control.send_sequence.val) ∧
      current.refined.send_chain = chainOf setup.source id (sendInput origin.birth current.refined.control.send_sequence.val) := by
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.initialized configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work result supported
  obtain ⟨origin, selected, associated, positioned⟩ := lookup configuration ready.initial.created ready.initial.credential snapshot
    (maintained.2 snapshot recorded) current present
  exact ⟨origin, selected, associated, by simp only [input, selected, Option.map_some], positioned_input setup.source origin.birth current positioned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.initialized
