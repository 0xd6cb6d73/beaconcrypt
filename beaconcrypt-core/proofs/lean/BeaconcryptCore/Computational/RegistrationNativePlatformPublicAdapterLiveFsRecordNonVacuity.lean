-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy
/-! Non-vacuity of the live record forward-secrecy endpoint on the F-WP37b positive-control setup (F-WP35b, step 2).

The record endpoint `ForwardSecrecy.record_lor` bounds the centered record-guessing advantage of any adversary, assuming functional decapsulation, full source correctness and a live-read budget; `ForwardSecrecy.record_lor_with_resources` adds the five resource clauses and the live-disclosure observation identity under the platform cost premises. A theorem whose premises never hold on a run where its event happens would say nothing. F-WP37b proved that the eligibility event of the literal record game has positive probability on an honest fixture run (`LiveFsRecordNonVacuityPremises.positive_link`), and step 1 proved every premise of both endpoints on that same setup (`LiveFsRecordNonVacuityPremises.record_premises : RecordPremises 1`).

This module applies both endpoints there: the tagged control configuration at the fixture primitives, the standard constructor leaves, identity index 0, identifier 0, caller RNG and persistent state `()`, the fixture budget, read cap one, the zero external caps and all cost bounds zero, once for the positive-control adversary (`control_record_lor`, `control_record_lor_with_resources`) and once for the retained-key adversary (`retained_record_lor`, `retained_record_lor_with_resources`). The premise list is closed: every Prop premise of the endpoint is supplied from `record_premises`, and the only remaining arguments are data the endpoint quantifies universally (Beacon count, fresh bounds, direction, filter, guess and CTX forgery fallback). The control primitives are deliberately insecure: nothing here asserts a small advantage. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac fixtureBudget testPosition
  laterReads)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun (retainedAdversary)
open RegistrationNativePlatformPublicAdapterRecordReachability (controlAdversary)
open RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises (record_premises zeroCaps)
open RegistrationNativePlatformPublicAdapterForwardSecrecy (recordGame targetLoss)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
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
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration

/-- `record_lor` applies to the F-WP37b positive-control adversary (one later read of the sender's chain after the Test) with every premise from `record_premises`; the premise list is closed. -/
theorem control_record_lor {n : Nat} (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (filter : RegistrationNativeLorEvents.Filter (Option RawCtxSourceSend.Encrypted)) (guess : Option RawCtxSourceSend.Encrypted → Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    (𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () false] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session false)) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () false] {true} ≤
      𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () true] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session false)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit
    (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback
    1 record_premises.functional record_premises.correct (record_premises.controlBounded d)

/-- `record_lor` applies to the F-WP37b retained-key adversary (the control client, one more send, the opposite raw receive and one skipped-key read) with every premise from `record_premises`; the premise list is closed. -/
theorem retained_record_lor {n : Nat} (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (filter : RegistrationNativeLorEvents.Filter (Option Bool)) (guess : Option Bool → Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    (𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () false] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session false)) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () false] {true} ≤
      𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () true] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session false)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit
    (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback
    1 record_premises.functional record_premises.correct (record_premises.retainedBounded d)

/-- `record_lor_with_resources` applies to the F-WP37b positive-control adversary: the pair conclusion, the five resource clauses at read cap one, zero cost bounds and zero caps, and the live-disclosure observation identity, with every premise from `record_premises`; the premise list is closed. -/
theorem control_record_lor_with_resources {n : Nat} (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (filter : RegistrationNativeLorEvents.Filter (Option RawCtxSourceSend.Encrypted)) (guess : Option RawCtxSourceSend.Encrypted → Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ((𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () false] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session false)) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () false] {true} ≤
      𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () true] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) session false))) ∧
    (∀ (session : Session fixtureBudget) (winning : Bool),
      RegistrationNativePlatformPublicAdapterLiveFsResources.Resources (n := n) (Tagged fixtureTag fixtureHmac) bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess 0 0#u64 () ()
        1 0 0 0 0 zeroCaps session winning) ∧
    (∀ decision : RegistrationNativeExperiment.Public → Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State →
        RegistrationNativePlatformPublicAdapterStore.Store n Unit Unit (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n Unit Unit Unit control) → Bool,
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged fixtureTag fixtureHmac) 0 0#u64 () bounds .P (controlAdversary d (testPosition d) (laterReads d))
        (fun publication output => match output.1 with
          | .ok (value, returned) => decision publication value (RegistrationNativePlatformPublicAdapterSourceRuntime.join returned output.2)
          | .fail _ | .div => false) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds .P (controlAdversary d (testPosition d) (laterReads d))
        (fun created credential publication result => decision publication (result.1, result.2.1)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical (Tagged fixtureTag fixtureHmac) created credential result.2))) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  have endpoint := RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources (n := n) (Tagged fixtureTag fixtureHmac) objects
    ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (controlAdversary d (testPosition d) (laterReads d)) fixtureBudget filter guess ()
    fallback 1 record_premises.functional record_premises.correct (record_premises.controlBounded d) zeroCaps record_premises.allocation
    0 0 0 0 record_premises.generation record_premises.signing record_premises.keygenBound record_premises.encapBound
    record_premises.registrationBound record_premises.peerBound record_premises.bytesBound record_premises.packetsBound
  ⟨endpoint.1, endpoint.2.1, fun decision =>
    (congrArg (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged fixtureTag fixtureHmac) 0 0#u64 () bounds .P
      (controlAdversary d (testPosition d) (laterReads d))) (by
        funext publication output
        obtain ⟨result, store⟩ := output
        cases result with
        | ok value => obtain ⟨value, returned⟩ := value; rfl
        | fail _ => rfl
        | div => rfl)).trans (endpoint.2.2 decision)⟩

/-- `record_lor_with_resources` applies to the F-WP37b retained-key adversary: the pair conclusion, the five resource clauses at read cap one, zero cost bounds and zero caps, and the live-disclosure observation identity, with every premise from `record_premises`; the premise list is closed. -/
theorem retained_record_lor_with_resources {n : Nat} (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (filter : RegistrationNativeLorEvents.Filter (Option Bool)) (guess : Option Bool → Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ((𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () false] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session false)) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () false] {true} ≤
      𝒟[recordGame (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () true] {true} +
        (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session true) + 2⁻¹ * (∑ session, targetLoss (n := n) (Tagged fixtureTag fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess () fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) session false))) ∧
    (∀ (session : Session fixtureBudget) (winning : Bool),
      RegistrationNativePlatformPublicAdapterLiveFsResources.Resources (n := n) (Tagged fixtureTag fixtureHmac) bounds (retainedAdversary d) fixtureBudget filter guess 0 0#u64 () ()
        1 0 0 0 0 zeroCaps session winning) ∧
    (∀ decision : RegistrationNativeExperiment.Public → Option Bool × RegistrationNativeLedger.State →
        RegistrationNativePlatformPublicAdapterStore.Store n Unit Unit (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n Unit Unit Unit control) → Bool,
      RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged fixtureTag fixtureHmac) 0 0#u64 () bounds .P (retainedAdversary d)
        (fun publication output => match output.1 with
          | .ok (value, returned) => decision publication value (RegistrationNativePlatformPublicAdapterSourceRuntime.join returned output.2)
          | .fail _ | .div => false) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) (Tagged fixtureTag fixtureHmac) record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds .P (retainedAdversary d)
        (fun created credential publication result => decision publication (result.1, result.2.1)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical (Tagged fixtureTag fixtureHmac) created credential result.2))) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  have endpoint := RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources (n := n) (Tagged fixtureTag fixtureHmac) objects
    ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d) fixtureBudget filter guess ()
    fallback 1 record_premises.functional record_premises.correct (record_premises.retainedBounded d) zeroCaps record_premises.allocation
    0 0 0 0 record_premises.generation record_premises.signing record_premises.keygenBound record_premises.encapBound
    record_premises.registrationBound record_premises.peerBound record_premises.bytesBound record_premises.packetsBound
  ⟨endpoint.1, endpoint.2.1, fun decision =>
    (congrArg (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged fixtureTag fixtureHmac) 0 0#u64 () bounds .P
      (retainedAdversary d)) (by
        funext publication output
        obtain ⟨result, store⟩ := output
        cases result with
        | ok value => obtain ⟨value, returned⟩ := value; rfl
        | fail _ => rfl
        | div => rfl)).trans (endpoint.2.2 decision)⟩

/-! ### Value guards: each instance uses the actual endpoint and the step-1 premise bundle -/

#guard_full_output_values control_record_lor includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor,
  RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.record_premises]

#guard_full_output_values retained_record_lor includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor,
  RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.record_premises]

#guard_full_output_values control_record_lor_with_resources includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources,
  RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.record_premises]

#guard_full_output_values retained_record_lor_with_resources includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources,
  RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.record_premises]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.control_record_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.control_record_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.retained_record_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.retained_record_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.control_record_lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.control_record_lor_with_resources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.retained_record_lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity.retained_record_lor_with_resources

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuity
