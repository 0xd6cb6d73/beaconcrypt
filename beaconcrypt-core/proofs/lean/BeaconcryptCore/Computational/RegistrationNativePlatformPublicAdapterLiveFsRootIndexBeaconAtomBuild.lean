-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildSelected

/-! The actual selected Accept and successful Build preserve one public KEM ciphertext through the same adaptive client run. Permanent Build receipts survive consumed tokens and later callbacks. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom (ciphertextOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (libClient productRun)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (decisionG projC)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (headKind headTag taggedKind)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

section Source
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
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
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source


/-- The selected Accept publishes the reserved ciphertext on its successful Build. -/
def BuildChallenge : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session,
    ∀ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2),
    ∀ candidate roots, ∀ r ∈ support (libClient configuration bounds adversary budget previous ready σ prepared candidate roots),
    ∀ session response, PqxdhDeploymentTranscript.buildOf r.1.2.ledger.ledger.transcript session = some response →
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical r.1.2.ledger.ledger.transcript session = some σ.1.val →
      RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey setup.source.crypto
        (RegistrationNativeWire.ledgerCodec canonical) r.1.2.ledger.ledger.transcript session = some prepared.publicKey →
      (ciphertextOf canonical response.serialized).map PqxdhPhase2InputBytes.ciphertext = some prepared.challenge

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual stopped client run derives its permanent successful Build receipts from its own initialized source. -/
theorem lib_buildHistory :
    ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session,
      ∀ prepared : Prepared KemSK, ∀ candidate roots,
      ∀ r ∈ support (libClient configuration bounds adversary budget previous ready σ prepared candidate roots),
      BuildHistory r.1.2.ledger.ledger.transcript r.2.2 := by
  intro packet ready returned σ prepared candidate roots r hr
  have cold := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned (RegistrationNativeSecretWordKemPool.empty, none) ∅ roots
  have initial : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup)
      ClientState.initial
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨⟨cold, ?_, rfl⟩, ?_, ?_⟩
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered]
    · intro owner info found
      simp [ClientState.initial] at found
    · intro snapshot present
      simp [ClientState.initial] at present
  have counters := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned
  have history : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant (KemSK := KemSK)
      ClientState.initial
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨rfl, ?_⟩
    change RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History RegistrationNativeConcreteCodec.wire
      [] [] ready.initial.state.parsedAccepts ready.initial.state.server.sessions.length
    simpa only [counters.1, counters.2, List.length_nil] using
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.empty RegistrationNativeConcreteCodec.wire
  exact client_program_buildHistory configuration ready.initial.created ready.initial.credential
    σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val
    setup.source.crypto (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    (some σ.2.val) ready.initial.public.serverKeyId bounds (adversary ready.initial.public) ClientState.initial _ r
    initial history buildHistory_empty hr

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The selected producer's actual Build serializes its reserved ciphertext, derived without an extra coupling premise. -/
theorem build_challenge : BuildChallenge (n := n) configuration identityIndex identifier rng bounds adversary budget previous := by
  intro packet ready returned σ prepared _prepared candidate roots r hr session response built ordinal key
  have buildHistory := lib_buildHistory (n := n) configuration objects ensureInit serverEd identityIndex identifier rng
    bounds adversary budget previous packet ready returned σ prepared candidate roots r hr
  obtain ⟨entry, member, handleEq, encoded⟩ := buildHistory session response built
  have actualLive := RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.lib_live
    (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget previous
    packet ready returned σ prepared candidate roots r hr
  obtain ⟨good, records⟩ := actualLive
  obtain ⟨_admitted, raw, acceptRaw, candidateRaw, ordinalRaw, keysRaw⟩ := records entry member
  have ord : entry.ordinal = σ.1.val := by
    rw [ordinal_canonical, ← handleEq, ordinalRaw] at ordinal
    exact Option.some.inj ordinal
  have keyIs : RegistrationRootInput.pqKey entry.binding.context.authenticated.registration.beacon_pq_public_key = prepared.publicKey := by
    rw [← handleEq] at key
    simp [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, acceptRaw, candidateRaw, keysRaw, RegistrationRootInput.keys] at key
    exact key
  have ciphertextEq := selected_ciphertext configuration ready.initial.created ready.initial.credential
    σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val entry (good entry member) ord keyIs
  have original : RegistrationNativeResponseCiphertext.EncodedFrom RegistrationNativePlatformConcreteSource.wire.encodeResponse
      (PqxdhAcceptedRegistration.ciphertextArray prepared.challenge) response.serialized := ciphertextEq ▸ encoded
  have decoded := RegistrationNativeResponseCiphertext.readback_ciphertext RegistrationNativeConcreteCodec.wire
    RegistrationNativeConcreteCodec.response_readback _ _ original
  have rawCiphertext : ciphertextOf canonical response.serialized = some (PqxdhAcceptedRegistration.ciphertextArray prepared.challenge) := by
    simpa only [ciphertextOf, RegistrationNativeWire.ledgerCodec, RegistrationNativeWire.readResponse, RegistrationNativePlatformOrdinaryExperiment.canonicalWire] using decoded
  rw [rawCiphertext]
  simp only [Option.map_some]
  exact congrArg some ((PqxdhPhase2InputBytes.ciphertext_roundtrip (PqxdhAcceptedRegistration.ciphertextArray prepared.challenge) prepared.challenge).2)

#guard_full_output_values lib_buildHistory includes [client_program_buildHistory,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned]
#guard_full_output_values build_challenge includes [lib_buildHistory, selected_ciphertext,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.lib_live,
  RegistrationNativeResponseCiphertext.readback_ciphertext]

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.BuildChallenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.BuildChallenge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.lib_buildHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.lib_buildHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.build_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.build_challenge
