-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original first Test draws its original bit and emits a new source send on the warmed honest session. Exact equations retain the full incoming ledger and every actual primitive/native poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core embed modeEmbed)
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

open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle testLeft testRight testLeftSlice testRightSlice test_messages_admissible test_source_bytes test)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend (runFrom handler)

/-- The one original Test ledger receipt keeps the original bit, selected handle and count one, with only one appended Test entry. -/
def testLedger (ledger : Ledger) (direction : Direction) (bit : Bool) (reply : Option RawCtxSourceSend.Encrypted) : Ledger :=
  ⟨{ledger.ledger.record (.inr (.test (testHandle direction) testLeft testRight)) reply with
      test := some ⟨bit, testHandle direction, 1⟩},
    ledger.transcript ++ [⟨.inr (.test (testHandle direction) testLeft testRight), reply⟩]⟩

private theorem lower_coin (size : Nat) :
    simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower wire)
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inl size)) =
    (RegistrationNativeRawAdapter.TypedSpec.query (.inl size) : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower,
    QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLedgerCompile.query_native _ (by trivial)]
  rfl

private theorem lower_server (kid : U64) (bytes : Pqxdh.Bytes) :
    simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower wire)
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.serverSend kid bytes))) =
    (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend kid bytes)) : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower,
    QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLedgerCompile.query_native _ (by trivial)]
  rfl

private theorem lower_beacon (index : Nat) (bytes : Pqxdh.Bytes) :
    simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower wire)
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.beaconSend index bytes))) =
    (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend index bytes)) : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower,
    QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLedgerCompile.query_native _ (by trivial)]
  rfl

/-- The public original Test lowers to its actual source coin and native send, appending only the single full Test receipt. -/
theorem typed_test (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (fresh : ledger.ledger.test = none) (direction : Direction) :
    (handler crypto serverKid bounds (.inr (.test (testHandle direction) testLeftSlice testRightSlice))).run ledger = (do
      let chosen : Fin 2 ← (RegistrationNativeRawAdapter.TypedSpec.query (.inl 1) : OracleComp RegistrationNativeRawAdapter.TypedSpec _)
      let bit := decide (chosen = 1)
      let reply ← match direction with
        | .serverToBeacon => RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend 1#u64 (if bit then testRight else testLeft)))
        | .beaconToServer => RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend 0 (if bit then testRight else testLeft)))
      pure (reply, testLedger ledger direction bit reply)) := by
  change simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower wire)
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P
        (.inr (.test (testHandle direction) testLeftSlice testRightSlice))).run ledger) = _
  cases direction <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query]
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy, RegistrationNativeInterface.observeFull,
      simulateQ_spec_query]
    change simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower wire)
      (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
        ((RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds
          (.inr (.test _ testLeft testRight))).run ledger)) = _
    simp only [RegistrationNativeLedger.handler, PqxdhDeploymentSecrecy.ledgerImpl,
      test_messages_admissible, ite_true, fresh, PqxdhDeploymentSecrecy.send, testHandle,
      StateT.run, map_bind, map_pure, simulateQ_bind, simulateQ_map, simulateQ_spec_query, simulateQ_pure,
      RegistrationNativeLedger.legacyLift, PqxdhDeploymentSecrecy.drawBit, PqxdhDeploymentSecrecy.coin]
    simp only [bind_map_left]
    rw [lower_coin]
    apply bind_congr
    intro chosen
    first | rw [lower_beacon] | rw [lower_server]
    rfl

/-- The actual full original Test starts its source send from the actual post-coin Native and complete incoming ledger. -/
theorem run_test (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (fresh : ledger.ledger.test = none) (direction : Direction)
    (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (test direction) before previous = (do
      let drawn : (Fin 2 × Native n) × Unit ← ((implementation sharedTag hmac created owned (.inl 1)).run before).run previous
      let bit := decide (drawn.1.1 = (1 : Fin 2))
      let emitted ← match direction with
        | .serverToBeacon => ((implementation sharedTag hmac created owned
            (.inr (.serverSend 1#u64 (if bit then testRight else testLeft)))).run drawn.1.2).run drawn.2
        | .beaconToServer => ((implementation sharedTag hmac created owned
            (.inr (.beaconSend 0 (if bit then testRight else testLeft)))).run drawn.1.2).run drawn.2
      pure (((emitted.1.1, testLedger ledger direction bit emitted.1.1), emitted.1.2), emitted.2)) := by
  unfold runFrom test
  rw [simulateQ_spec_query, typed_test _ _ _ ledger fresh direction]
  cases direction <;>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  all_goals rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.typed_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.typed_test

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test
