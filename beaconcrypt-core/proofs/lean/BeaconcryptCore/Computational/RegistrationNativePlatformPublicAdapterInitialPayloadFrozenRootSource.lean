-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
/-! Eligible frozen initial challenges retain their actual pre-clear source root request and authentication occurrence, derived from the literal initialized callback model. This source-only receipt survives every later failure and does not assert origin or nonce freshness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrozenRootSource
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



variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)


/-- Eligibility internally supplies the actual frozen token and original private source root request, with the same retained nonce and public agreement fields. -/
theorem eligible (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.1.2.1.initial.selected = some dispatch)
    {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (admitted : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J setup.source.crypto codec dispatch.target) :
    ∃ token frozen authentication accepted birth,
      ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted birth,
      dispatch.before.tokens dispatch.session = some token ∧
      result.2.1.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects
        configuration ready.initial.created ready.initial.credential frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      authentication.registration = token.registration ∧
      authentication.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      receipt.root ∈ result.2.1.1.2.2.roots ∧
      authentication.callback = receipt.root.sourceOrdinal ∧
      receipt.root.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      (∃ opening : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.RootState
        (n := n) (source := source) (P := P) (KemSK := KemSK),
        receipt.root.callbackStart = some opening ∧ dispatch.session = opening.1.1.1.server.sessions.length) ∧
      ∃ original binding, receipt.pending.candidate = .Server original binding ∧
        receipt.root.request.input = original.root_key_input.bytes ∧
        original.registration_id = accepted.pending.registration_id ∧
        original.server_binding = accepted.pending.server_binding ∧
        original.beacon_identity_public_key = accepted.pending.beacon_identity_public_key ∧
        original.ephemeral_public_key = accepted.pending.ephemeral_public_key ∧
        original.kem_ciphertext = accepted.pending.kem_ciphertext ∧ binding = accepted.binding := by
  obtain ⟨token, _accepted, _keys, _owner, present, _rest⟩ := admitted
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenExecution.initialized_knowledge
    configuration objects ensureInit serverEd identityIndex identifier rng correct previous packet ready returned bounds bit work result supported
  obtain ⟨frozen, authentication, stored, same, recorded, equal, linked⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.lookup_auth configuration ready.initial.created ready.initial.credential
      result.2.1 maintained dispatch selected token present
  obtain ⟨accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ := linked
  exact ⟨token, frozen, authentication, accepted, birth, receipt, present, stored, same, recorded, equal,
    matched, reached, ordinal, command, frontier,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields.receipt setup.source setup.hmac accepted birth receipt⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrozenRootSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrozenRootSource.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrozenRootSource.eligible
