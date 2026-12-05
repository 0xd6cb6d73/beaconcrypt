-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceRows

/-! The actual same-run pre-Build token root and its source receipt determine the initial witness byte blocks. Eligibility supplies the original root-demand provenance internally; decoding does not infer a root recipe by equating keys or installing a compatible native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)







/-- An eligible decoded witness has the same actual retained token/root demand and exact forbidden byte list, before any challenge Build succeeds. -/
theorem initialized_decoded_root (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) (work : OracleComp Combined Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
      configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit)
      (simulateQ (production (source := source) (KemSK := KemSK)) work)).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget) (w : Witness budget)
    (found : decode setup.source wire budget result.2.1.2.1.initial result.2.1.2.1.clock result.2.1.1.1.2 = some w)
    (eligible : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible setup.source.crypto
      (RegistrationNativeWire.ledgerCodec wire) result.2.1.2.1.initial = true) :
    ∃ dispatch token frozen, ∃ authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt,
      ∃ accepted birth,
      ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted birth,
      result.2.1.2.1.initial.selected = some dispatch ∧ w.token = dispatch.session ∧
      dispatch.before.tokens w.token = some token ∧ token.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      result.2.1.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects
        configuration ready.initial.created ready.initial.credential frozen ∧
      frozen.1.1.1.1.server.sessions[w.token]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      authentication.callback = receipt.root.sourceOrdinal ∧
      receipt.root.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      receipt.root ∈ result.2.1.1.2.2.roots ∧
      w.root = accepted.root ∧ w.blocked = initialBlocks setup.source accepted.root ∧
      PqxdhRootTableInitialization.rootArray receipt.read.root = w.root.bytes ∧
      accepted.pending.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8 := by
  obtain ⟨dispatch, token, _designated, _keys, _index, frozen, authentication, accepted, birth, receipt,
      selected, present, _designation, _verified, _created, _published, registration, _registrationId,
      stored, sourceObjects, slot, _chronology, _sameRegistration, member, ordinal, command, _frontier,
      installed, cleared, _original⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness.eligible_witness configuration objects ensureInit serverEd
      identityIndex identifier rng correct previous packet ready returned bounds bit
      (simulateQ (production (source := source) (KemSK := KemSK)) work) result called (RegistrationNativeWire.ledgerCodec wire) eligible
  let decoded := Classical.choice (decode_receipt setup.source wire budget _ _ _ w found)
  have sameDispatch : decoded.dispatch = dispatch := Option.some.inj (decoded.selected.symm.trans selected)
  have tokenSession : w.token = dispatch.session := decoded.session.trans (congrArg (·.session) sameDispatch)
  have decodedPresent : dispatch.before.tokens dispatch.session = some decoded.token := by
    rw [← sameDispatch, ← decoded.session]
    exact decoded.present
  have tokenEq : decoded.token = token := Option.some.inj (decodedPresent.symm.trans present)
  have root : w.root = accepted.root := decoded.root.trans
    ((congrArg (fun value : beaconcrypt_public_wrapper.server.RegistrationOutput => value.registration.agreement.root) tokenEq).trans
      (congrArg (fun value : peer.ConsumedRegistration => value.agreement.root) registration))
  refine ⟨dispatch, token, frozen, authentication, accepted, birth, receipt, selected, tokenSession, ?_, registration,
    stored, sourceObjects, ?_, ordinal, command, member, root, ?_, ?_, cleared⟩
  · rw [tokenSession]
    exact present
  · rw [tokenSession]
    exact slot
  · rw [decoded.blocked, root]
  · rw [root]
    exact installed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_decoded_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_decoded_root
