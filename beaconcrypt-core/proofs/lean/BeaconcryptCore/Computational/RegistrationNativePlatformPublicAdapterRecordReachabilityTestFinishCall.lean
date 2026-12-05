-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The actual public Finish continuation retains its original full ledger and the exact typed callback reply in the same source audit. This keeps its honest Build prefix and reached physical carrier coupled. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall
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





open RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun (runFrom)
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev Query := RegistrationNativeRawAdapter.TypedSpec

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The original public Finish continuation performs exactly the parsed typed callback and retains its full Rust reply in the same query program. -/
theorem typed_finish (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (encoded : Pqxdh.Bytes) (fits : encoded.length ≤ Usize.max) :
    (simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler crypto serverKid bounds)
      (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits)))))).run ledger =
    (fun reply => (RegistrationNativeRawAdapter.resultOption reply,
      RegistrationNativeLedger.record ledger ⟨.inl (.inr (.finish 0 encoded)), RegistrationNativeRawAdapter.resultOption reply⟩)) <$>
      (Query.query (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded))) : OracleComp Query _) := by
  simp only [simulateQ_spec_query, modeEmbed]
  change (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler crypto wire serverKid bounds .P
    (.inr (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits)))).run ledger = _
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
  simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand]
  rw [plaintext_bytes encoded fits]
  change (fun reply : Option Pqxdh.Bytes => (reply, RegistrationNativeLedger.record ledger
    ⟨.inl (.inr (.finish 0 encoded)), reply⟩)) <$>
      (RegistrationNativeRawAdapter.resultOption <$> (Query.query (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded))) : OracleComp Query _)) = _
  rw [Functor.map_map]

/-- The actual public Finish source cut retains its precise typed reply and before/after entry in that same source audit. -/
theorem finish_supported (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (encoded : Pqxdh.Bytes) (fits : encoded.length ≤ Usize.max)
    (before : Base (n := n) sharedTag hmac created owned)
    (result : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac created owned)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger
      (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits))))) before)) :
    ∃ actual : (RustM (Option Pqxdh.Bytes) × Native n) × Unit,
      actual ∈ support (((implementation sharedTag hmac created owned
        (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded)))).run before.1.1.1.1).run before.1.1.1.2) ∧
      result.1 = (RegistrationNativeRawAdapter.resultOption actual.1.1,
        RegistrationNativeLedger.record ledger ⟨.inl (.inr (.finish 0 encoded)), RegistrationNativeRawAdapter.resultOption actual.1.1⟩) ∧
      result.2.1.1.1 = (actual.1.2, actual.2) ∧
      result.2.1.1.2.calls = before.1.1.2.calls ++
        [⟨.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded)), before.1.1.1, actual.1.1, (actual.1.2, actual.2)⟩] := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have projected := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend.logged_frontend
    sharedTag hmac created owned created.server.server.metadata.sender bounds ledger
    (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits))))) before
  have audited : (result.1, result.2.1.1) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterTypedAudit.handler
        (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created owned)
        (RegistrationNativePlatformPublicAdapterAuditModel.failure owned))
        ((simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler
          (taggedSetup sharedTag hmac).source.crypto created.server.server.metadata.sender bounds)
          (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
            (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits)))))).run ledger)).run before.1.1) := by
    rw [← projected, support_map]
    exact ⟨result, supported, rfl⟩
  rw [typed_finish] at audited
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at audited
  obtain ⟨auditedPacket, called, resultEq⟩ := audited
  simp only [RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, support_map] at called
  obtain ⟨nativePacked, sourceNative, auditEq⟩ := called
  simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual, StateT.run, support_map] at sourceNative
  obtain ⟨actual, sourceCall, packedEq⟩ := sourceNative
  cases auditEq
  cases packedEq
  have values := congrArg Prod.fst resultEq
  have states := congrArg Prod.snd resultEq
  have calls := congrArg (fun state => state.2.calls) states
  refine ⟨actual, sourceCall, values.symm, (congrArg Prod.fst states).symm, ?_⟩
  exact calls.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.typed_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.typed_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported
