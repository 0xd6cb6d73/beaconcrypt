-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! A generic ignored-read interleaver accepts separate finite request lists before base queries and at return. Its operational laws preserve the actual source carrier/tape and recover the original client for empty schedules; no final indexed fixture convention or event projection is selected here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave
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






private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))


private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev ReadSpec := RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec control Unit
variable {I Reader Response : Type} {base : OracleSpec I}


open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads source_sequence)

/-- Generic base-query insertion with independent before-query and return schedules. The final public-boundary/list convention is not instantiated here. -/
def interleave (beforeQuery atReturn : Nat → List Request) (work : OracleComp base A) : Nat → OracleComp (base + ReadSpec) A :=
  OracleComp.construct (C := fun _ => Nat → OracleComp (base + ReadSpec) A)
    (fun value cursor => do
      let _ ← emitReads (atReturn cursor)
      pure value)
    (fun query _ recurse cursor => do
      let _ ← emitReads (beforeQuery cursor)
      let reply ← (base + ReadSpec).query (.inl query)
      recurse reply (cursor + 1)) work

/-- Empty insertion schedules are exactly the original embedded client, for every adaptive original query tree. -/
theorem zero_insertion (work : OracleComp base A) (cursor : Nat) :
    interleave (fun _ => []) (fun _ => []) work cursor =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed base) work := by
  induction work using OracleComp.inductionOn generalizing cursor with
  | pure value => simp only [interleave, OracleComp.construct_pure, emitReads, pure_bind, simulateQ_pure]
  | query_bind query next ih =>
      simp only [interleave, OracleComp.construct_query_bind, emitReads, pure_bind,
        simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosure.embed]
      congr 1
      funext reply
      exact ih reply _

/-- Any such finite ignored reads leave the actual original source computation, every source poststate and the whole operation tape unchanged after history erasure. -/
theorem source_erasure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (beforeQuery atReturn : Nat → List Request)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (cursor : Nat)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
        (interleave beforeQuery atReturn work cursor)).run (before, history) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned) work).run before := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  induction work using OracleComp.inductionOn generalizing cursor before history with
  | pure value =>
      simp only [interleave, OracleComp.construct_pure, simulateQ_bind, StateT.run_bind,
        source_sequence, pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [interleave, OracleComp.construct_query_bind, simulateQ_bind, StateT.run_bind]
      rw [source_sequence]
      simp only [pure_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler,
        StateT.run, map_bind, bind_map_left]
      apply bind_congr
      rintro ⟨reply, current⟩
      exact ih reply (cursor + 1) current _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.interleave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.interleave

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.zero_insertion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.zero_insertion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.source_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.source_erasure
