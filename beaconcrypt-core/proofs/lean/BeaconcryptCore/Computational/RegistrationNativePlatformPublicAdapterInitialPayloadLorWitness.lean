-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrozenRootSource
/-! Private eligibility witness for the initial-payload challenge.

The initial-payload eligibility bit `InitialPayloadEligibility.eligible` is a Boolean over the private instrumentation `InitialPayloadRuntime.Private`. This module unpacks it into the private data that later forward-secrecy events need, without adding any assumption.

* `selected_witness` and `private_witness` work on any private trace, in particular on `LiveDisclosureInitialExecution.initialPrivate`: eligibility holds exactly when a challenge dispatch was frozen whose source token is still present and whose public designation prefix names an accepted packet with verified keys, a created owner index and a matching owner publication.
* `eligible_witness` works on a supported run of the initialized root-knowledge model. From the eligibility bit alone it recovers the frozen source snapshot, the actual Server token and its consumed agreement, the Server-assigned 64-byte registration identifier of that token, the native Server session slot holding the same agreement, the token-chronology authentication receipt, the private root-demand receipt with its installed root and cleared root-key input, and the original root request fields. This is the repackaging of `InitialPayloadFrozenRootSource.eligible` with the eligibility test discharged internally.

All of this is private trace data. None of it is part of the adversary-visible public result, and nothing here asserts origin freshness, nonce freshness or any secrecy property. The first-record stage of the challenged Build is emitted only inside a successful Build callback, after dispatch; eligibility survives every Build failure, so the witness carries the pre-Build first-record input instead (the token's root chain, equal to the installed root, and its cleared root-key input). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Dispatch Private)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (J eligible designationPrefix)

section Trace
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {R : Type}

/-- Eligibility holds exactly when the private trace froze a challenge dispatch whose target satisfies the event `J`. -/
theorem selected_witness {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (trace : Private R) :
    eligible crypto codec trace = true ↔ ∃ dispatch, trace.selected = some dispatch ∧ J crypto codec dispatch.target := by
  rcases trace with ⟨selected, application, transcript⟩
  cases selected with
  | none => simp [eligible]
  | some dispatch => simp [eligible]

/-- An eligible private trace exposes its frozen dispatch, the present source token, the designated accepted packet with verified keys, and an actual created owner index publishing the same identity and PQ key. -/
theorem private_witness {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (trace : Private R)
    (holds : eligible crypto codec trace = true) :
    ∃ dispatch token designated keys owner,
      trace.selected = some dispatch ∧
      dispatch.before.tokens dispatch.session = some token ∧
      (PqxdhDeploymentTranscript.acceptOf (designationPrefix dispatch.publicBefore) dispatch.session).bind
        (PqxdhDeploymentTranscript.candidateOf codec) = some designated ∧
      PqxdhDeploymentTranscript.acceptedKeys crypto designated = some keys ∧
      owner < (PqxdhDeploymentTranscript.summarize (designationPrefix dispatch.publicBefore)).owners.length ∧
      PqxdhDeploymentTranscript.Publishes codec (designationPrefix dispatch.publicBefore) designated keys.2.pqKey owner := by
  obtain ⟨dispatch, selected, token, designated, keys, owner, present, receipt, verified, created, published⟩ :=
    (selected_witness crypto codec trace).mp holds
  exact ⟨dispatch, token, designated, keys, owner, selected, present, receipt, verified, created, published⟩

end Trace

section Execution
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- The frozen source objects expose exactly the token table of the frozen strong carrier, so a present frozen token is related to its native consumed session slot. -/
private theorem frozen_token (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (frozen : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential)
    (handle : Nat) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (present : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects
      configuration created credential frozen).tokens handle = some token) :
    ∃ consumed, frozen.1.1.1.1.server.sessions[handle]? = some (some consumed) ∧
      AdapterPublicWrapperState.Token token consumed :=
  RegistrationNativePlatformExtractedSdkCarrier.source_token configuration.view configuration.views setup.joint
    created credential frozen.1.1.1 frozen.1.2.base handle token present

/-- Eligibility of the frozen initial challenge internally supplies the actual frozen token, its consumed agreement and Server-assigned registration identifier, the native session slot, the designation and owner receipts, the token-chronology authentication, and the private root receipt with installed root and cleared root-key input. Everything is private trace data; nothing enters the public result. -/
theorem eligible_witness (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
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
    {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (holds : eligible setup.source.crypto codec result.2.1.2.1.initial = true) :
    ∃ dispatch token designated keys owner frozen authentication accepted birth,
      ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted birth,
      result.2.1.2.1.initial.selected = some dispatch ∧
      dispatch.before.tokens dispatch.session = some token ∧
      (PqxdhDeploymentTranscript.acceptOf (designationPrefix dispatch.publicBefore) dispatch.session).bind
        (PqxdhDeploymentTranscript.candidateOf codec) = some designated ∧
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto designated = some keys ∧
      owner < (PqxdhDeploymentTranscript.summarize (designationPrefix dispatch.publicBefore)).owners.length ∧
      PqxdhDeploymentTranscript.Publishes codec (designationPrefix dispatch.publicBefore) designated keys.2.pqKey owner ∧
      token.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      token.registration_id = accepted.pending.registration_id.bytes ∧
      result.2.1.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects
        configuration ready.initial.created ready.initial.credential frozen ∧
      frozen.1.1.1.1.server.sessions[dispatch.session]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      authentication.registration = token.registration ∧
      receipt.root ∈ result.2.1.1.2.2.roots ∧
      authentication.callback = receipt.root.sourceOrdinal ∧
      receipt.root.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      (∃ opening : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.RootState
        (n := n) (source := source) (P := P) (KemSK := KemSK),
        receipt.root.callbackStart = some opening ∧ dispatch.session = opening.1.1.1.server.sessions.length) ∧
      PqxdhRootTableInitialization.rootArray receipt.read.root = accepted.root.bytes ∧
      accepted.pending.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8 ∧
      ∃ original, receipt.pending.candidate = .Server original accepted.binding ∧
        receipt.root.request.input = original.root_key_input.bytes ∧
        original.registration_id = accepted.pending.registration_id ∧
        original.server_binding = accepted.pending.server_binding ∧
        original.beacon_identity_public_key = accepted.pending.beacon_identity_public_key ∧
        original.ephemeral_public_key = accepted.pending.ephemeral_public_key ∧
        original.kem_ciphertext = accepted.pending.kem_ciphertext := by
  obtain ⟨dispatch, selected, target⟩ := (selected_witness setup.source.crypto codec _).mp holds
  obtain ⟨token, designated, keys, owner, present, designation, verified, created, published⟩ := id target
  obtain ⟨token', frozen, authentication, accepted, birth, receipt, present', stored, same, chronology, equal,
      matched, member, ordinal, command, frontier, original, binding, candidate, input, registration, server,
      identity, ephemeral, ciphertext, bindingEq⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadFrozenRootSource.eligible configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit work result supported dispatch selected codec target
  have sameToken : token' = token := Option.some.inj (present'.symm.trans present)
  subst sameToken
  subst bindingEq
  obtain ⟨consumed, slot, related⟩ := frozen_token configuration ready.initial.created ready.initial.credential frozen
    dispatch.session token' (by rw [← same]; exact present')
  have consumedEq : consumed = (⟨accepted⟩ : peer.ConsumedRegistration) := related.1.symm.trans (equal.symm.trans matched)
  subst consumedEq
  exact ⟨dispatch, token', designated, keys, owner, frozen, authentication, accepted, birth, receipt,
    selected, present', designation, verified, created, published, equal.symm.trans matched, related.2,
    stored, same, slot, chronology, equal, member, ordinal, command, frontier, receipt.installed, receipt.cleared,
    original, candidate, input, registration, server, identity, ephemeral, ciphertext⟩

end Execution

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.selected_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.selected_witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.private_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.private_witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.eligible_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.eligible_witness
