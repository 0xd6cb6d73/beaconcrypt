-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWarm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest
import BeaconcryptCore.Computational.RegistrationNativeKemCandidateStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The actual physical honest-run witness supplies unchanged broad public LOR eligibility. The proof derives the cold fields from the same startup packet, follows its four original registration callbacks and actual Build response through successful Finish and one ordinary send, then uses the original sole-Test ledger. No cold-field, source-alignment or eligibility premise remains outside the local source witness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (rawRun)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore nativeCommand)

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation (position budget completeEntries)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix (ordinary_support build_prefix)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup (start start_native packet_started)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)

/-- Every actual reached non-first honest run satisfies the original broad public LOR eligibility observer. -/
theorem eligible (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n))
    (reached : RegistrationNativePlatformPublicAdapterRecordReachabilityTest.Reached sharedTag hmac bounds
      direction (position direction) publication output) :
    (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ =>
      RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire 0#u64 budget
        (fun _ => true) value) publication (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1 = true := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨packet, ready, returned, result, sampled, publicationEq, _supported, sourceReached, outputEq⟩ := reached
  subst publication
  subst output
  obtain ⟨cold, normal, _owned, owners, _pool, sessions, consumed, _counter, _matching, _configured, _rest⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields sharedTag hmac packet
  have coldEq : cold = ready := Option.some.inj (normal.symm.trans returned)
  subst cold
  obtain ⟨actualReady, readyReturned, started⟩ := packet_started sharedTag hmac packet sampled
  have actualReadyEq : actualReady = ready := Option.some.inj (readyReturned.symm.trans returned)
  subst actualReady
  obtain ⟨prefixCut, finished, warmed, actual, encoded, fits, prefixSupport, prefixReply, _root, _kem, _build,
    _finishSupport, finishSuccess, _finishState, finishLedger, _audit, warmSupport, _warm, clean, _testSupport, tested⟩ := sourceReached
  have nativePrefix := ordinary_support sharedTag hmac ready.initial.created ready.initial.credential bounds
    RegistrationNativeLedger.empty _ (start sharedTag hmac packet ready returned) prefixCut prefixSupport
  have atStart := start_native sharedTag hmac packet ready returned
  have startState := congrArg Prod.fst atStart
  have startPlatform := congrArg Prod.snd atStart
  rw [startState, startPlatform] at nativePrefix
  obtain ⟨raw, candidate, identity, keys, transcript, candidateRead, accepted, published⟩ :=
    RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix.fields sharedTag hmac
      ready.initial.created ready.initial.credential bounds (array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.mldsaPublic ready.initial.public.serverKeyId ready.initial.state () ⟨encoded, 1#u64⟩
      ((prefixCut.1, prefixCut.2.1.1.1.1), prefixCut.2.1.1.1.2) owners consumed sessions prefixReply nativePrefix
  have honestPrefix := build_prefix sharedTag hmac bounds ready.initial started
    (start sharedTag hmac packet ready returned) atStart prefixCut prefixSupport
  obtain ⟨tokenEncoded, response, _owner, _pending, _oneTime, _token, _pin, _cache, responseReply, responseRead,
    _found, _phase, _receipt, _extension, responseIdentity, _ephemeral, _ciphertext, _expected⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.build_token sharedTag hmac bounds
      ready.initial.created ((prefixCut.1, prefixCut.2.1.1.1.1), prefixCut.2.1.1.1.2) honestPrefix
  have encodedEq : tokenEncoded = encoded := congrArg (fun value : PqxdhServerRegistrationPublication.Response => value.serialized)
    (Option.some.inj (responseReply.symm.trans prefixReply))
  subst tokenEncoded
  have startupIdentity := RegistrationNativeStartupIdentity.identity (taggedSetup sharedTag hmac) control ensureInit
    0 0#u64 ready.initial started
  have responsePin : (RegistrationNativeWire.responsePacket response).public.identity_key =
      array 32#usize ready.initial.public.identity.ed25519 := by
    rw [responseIdentity]
    change PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).joint.publicKeys ready.initial.created.seed).ed25519 =
      array 32#usize ready.initial.created.publicIdentity.ed25519
    rw [startupIdentity.1]
    rfl
  obtain ⟨application, _finishedOwner, _established, _server, _peer, _shell, _beaconKernel, finishReply, _rest⟩ := finishSuccess
  have completed : finished.1.2.ledger.transcript = completeEntries (array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.serverKeyId raw encoded application := by
    rw [finishLedger]
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.afterLedger, prefixReply, Option.elim_some,
      RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishLedger, RegistrationNativeLedger.record,
      finishReply, RegistrationNativeRawAdapter.resultOption]
    rw [transcript]
    rfl
  have designated := RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation.finite_designated
    sharedTag hmac ready.initial.public.serverKeyId (array 32#usize ready.initial.public.identity.ed25519)
    raw encoded application candidate identity keys (RegistrationNativeWire.responsePacket response)
    candidateRead accepted published responseRead responsePin direction
  rw [← completed] at designated
  have nativeWarm := ordinary_support sharedTag hmac ready.initial.created ready.initial.credential bounds
    finished.1.2 _ finished.2 warmed warmSupport
  have warmFrame := RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWarm.warm_frame sharedTag hmac
    ready.initial.created ready.initial.credential bounds ready.initial.public.serverKeyId finished.1.2
    finished.2.1.1.1.1 finished.2.1.1.1.2 direction ((warmed.1, warmed.2.1.1.1.1), warmed.2.1.1.1.2) nativeWarm
  have warmDesignated := warmFrame.trans designated
  have startupFields := RegistrationNativeKemCandidateStartup.start_facts (taggedSetup sharedTag hmac) control ensureInit
    0 0#u64 ready.initial started
  have serverKid : ready.initial.public.serverKeyId = 0#u64 := startupFields.2.2
  rw [serverKid] at warmDesignated
  obtain ⟨chosen, _middle, _platform, emitted, _coin, testResult, _emitted, _admitted⟩ := tested
  have ledgerEq := congrArg (fun value => value.1.1.2) testResult
  change result.1.2 = RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 direction
    (decide (chosen = 1)) emitted.1.1 at ledgerEq
  have valueEq := congrArg (fun value => value.1.1.1) testResult
  change result.1.1 = emitted.1.1 at valueEq
  have finalDesignated : PqxdhDeploymentTranscript.designateIn (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) 0#u64 budget
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 direction
        (decide (chosen = 1)) emitted.1.1).ledger.transcript (testHandle direction) =
        some (⟨0, by decide⟩, ⟨0, by decide⟩) := by
    exact (RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame.designationIn_append
      sharedTag hmac 0#u64 budget warmed.1.2.ledger.transcript _ (by exact True.intro) (testHandle direction)).trans warmDesignated
  have finalEligible := RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlLedger.single_test_eligible
    sharedTag hmac 0#u64 budget warmed.1.2 clean direction (decide (chosen = 1)) emitted.1.1 emitted.1.1
    (⟨0, by decide⟩, ⟨0, by decide⟩) finalDesignated
  change RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire 0#u64 budget
    (fun _ => true) result.1 = true
  rw [show result.1 = (emitted.1.1,
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 direction
      (decide (chosen = 1)) emitted.1.1) from Prod.ext valueEq ledgerEq]
  exact finalEligible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness.eligible
