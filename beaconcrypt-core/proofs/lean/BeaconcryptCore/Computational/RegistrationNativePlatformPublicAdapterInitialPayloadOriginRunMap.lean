-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun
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
/-! Adding an already public startup value to the native client result changes only that result. The complete original source callbacks, private ledger, native state and platform poststate remain literal. The original initial-target origin event is preserved under this exact public result wrapper. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

variable {A B : Type} [primitive : AdapterSealPrimitive.Operations]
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
/-- Mapping a result adds no source query and retains both complete source poststates and the original ledger. -/
theorem run_map (bounds : FreshBounds) (work : OracleComp (RegistrationNativeInterface.ModeSpec .P) A)
    (mapResult : A → B) (before : Native) (previous : Platform) :
    ((RegistrationNativePlatformOrdinaryExperiment.run setup checks wire route representation created source credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds .P (mapResult <$> work) before).run previous) =
      (fun result => (((mapResult result.1.1.1, result.1.1.2), result.1.2), result.2)) <$>
        ((RegistrationNativePlatformOrdinaryExperiment.run setup checks wire route representation created source credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer bounds .P work before).run previous) := by
  simp only [RegistrationNativePlatformOrdinaryExperiment.run, RegistrationNativeFullCompiler.compile,
    RegistrationNativeRawAdapter.compile, RegistrationNativeLedger.wrap, RegistrationNativeInterface.asModeO,
    simulateQ_map, StateT.run_map]

/-- The literal public-startup result wrapper retains the same original initial-target changed-prekey event. -/
theorem tagged_changed (bounds : FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (publication : RegistrationNativeExperiment.Public) (before : Native) (previous : Platform)
    (result : (((RegistrationNativeExperiment.Public × (A × Monitor)) × RegistrationNativeLedger.State) × Native) × Platform)
    (supported : result ∈ support
      ((RegistrationNativePlatformOrdinaryExperiment.run setup checks wire route representation created source credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
          ((fun answer => (publication, answer)) <$> compile bit work {}) before).run previous))
    (target : PublicTarget) (stored : result.1.1.1.2.2.selected = some target)
    (exception : RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) target) :
    RegistrationNativeIdentityOriginEvents.Changed setup.joint canonical result.1.1.2.transcript result.1.2.beacons := by
  rw [run_map setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    bounds (compile bit work {}) (fun answer => (publication, answer)) before previous, support_map] at supported
  obtain ⟨actual, reached, same⟩ := supported
  cases same
  exact RegistrationNativePlatformPublicAdapterInitialPayloadOriginRun.changed
    setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      shortRejects bounds bit work before previous actual reached target stored exception

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap.run_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap.run_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap.tagged_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap.tagged_changed
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginRunMap
