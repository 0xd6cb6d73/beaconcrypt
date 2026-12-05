-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeChanged
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryTargetFields
import BeaconcryptCore.Computational.RegistrationNativeIdentityOriginLedger
import BeaconcryptCore.Computational.RegistrationNativeLorCanonical
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
import BeaconcryptCore.Computational.RegistrationNativeLedgerJournal
import BeaconcryptCore.Computational.RegistrationNativePrekeyPublicationTrace
import BeaconcryptCore.Computational.RegistrationNativeIdentityPublicationTrace
/-! The exact packed actual native initial client is the same original nested Native/platform source run, retaining every value and both full poststates. Its changed-public-prekey event therefore belongs to the original source event even on failed Build outcomes. This source packing is derived internally rather than supplied as a whole-execution hypothesis. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

variable {A : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "typed" => RegistrationNativePlatformOrdinaryKemClientJournal.actual setup checks wire route representation created credential
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "native" => RegistrationNativeRawAdapter.handler canonical typed
open RegistrationNativeOwnerRoster (Prefix)
open RegistrationNativePrekeyPublicationTrace (publication)
open RegistrationNativeOwnerFields (metadata)

open PqxdhEd25519EufCma (Phase1Candidate Phase1KeyTuple Ed25519PublicKey)
open PqxdhDeploymentInterface (FreshBounds Mode Budget Handle)
open RegistrationNativePrekeyEvents (Pinned GoodApp)
variable (shortRejects : ∀ (publicKey : Ed25519PublicKey) bytes, bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
include shortRejects


open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget designationPrefix)


omit shortRejects in
/-- Packing both real source states preserves the complete original initialized-client run. -/
theorem run_source (bounds : FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : Native) (previous : Platform) :
    RegistrationNativeFullCompiler.run setup.source.crypto canonical created.server.server.metadata.sender bounds typed .P (compile bit work {}) (before, previous) =
      (fun result => (result.1.1.1, (result.1.1.2, (result.1.2, result.2)))) <$>
        ((RegistrationNativePlatformOrdinaryExperiment.run setup checks wire route representation created source credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (compile bit work {}) before).run previous) := by
  rw [RegistrationNativeFullCompiler.compile_run]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (fun query => RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query))
      (RegistrationNativeFullCompiler.compile setup.source.crypto canonical created.server.server.metadata.sender bounds .P (compile bit work {}))).run
        (before, previous) = _
  rw [← RegistrationNativePlatformPackedState.simulate_pack]
  simp only [RegistrationNativePlatformPackedState.pack, StateT.run, Functor.map_map]
  rfl

/-- An original complete nested source run supplies the changed-prekey origin event for its same initial target, without successful Build/Finish assumptions. -/
theorem changed (bounds : FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : Native) (previous : Platform)
    (result : (((A × Monitor) × RegistrationNativeLedger.State) × Native) × Platform)
    (supported : result ∈ support
      ((RegistrationNativePlatformOrdinaryExperiment.run setup checks wire route representation created source credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (compile bit work {}) before).run previous))
    (target : PublicTarget) (stored : result.1.1.1.2.selected = some target)
    (exception : RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) target) :
    RegistrationNativeIdentityOriginEvents.Changed setup.joint canonical result.1.1.2.transcript result.1.2.beacons := by
  have reached : (result.1.1.1, (result.1.1.2, (result.1.2, result.2))) ∈ support
      (RegistrationNativeFullCompiler.run setup.source.crypto canonical created.server.server.metadata.sender bounds typed .P (compile bit work {}) (before, previous)) := by
    rw [run_source setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets bounds bit work before previous, support_map]
    exact ⟨result, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeChanged.changed
    setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      shortRejects bounds bit work (before, previous) _ reached target stored exception

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun.run_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun.run_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun.changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun.changed
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun
