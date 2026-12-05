-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Ignored narrow read replies preserve the exact source carrier and original full ledger for any finite read list, including repetitions and refusals. These operational laws do not choose a call-index schedule or a final reachability projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence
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

/-- A finite list of original narrow read queries, with replies intentionally unused by the fixture's future public callbacks. -/
def emitReads : List Request → OracleComp (base + ReadSpec) Unit
  | [] => pure ()
  | request :: rest => do
      let _ ← (base + ReadSpec).query (.inr request)
      emitReads rest

/-- No inserted read means exactly the original pure return. -/
theorem emitReads_nil : emitReads (base := base) [] = pure () := rfl

/-- Every actual finite source read sequence preserves the full physical carrier/tape and records exactly its original replies in chronological order. -/
theorem source_sequence (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (requests : List Request)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
      (emitReads (base := RegistrationNativePlatformPublicAdapterLowSpec.Spec) requests)).run (before, history) =
    pure ((), (before, requests.foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.1.1.1.1) prior) history)) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  induction requests generalizing history with
  | nil => simp only [emitReads, simulateQ_pure, StateT.run_pure, List.foldl_nil]
  | cons request rest ih =>
      simp only [emitReads, simulateQ_bind, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler, StateT.run, List.foldl_cons]
      exact ih _

/-- Forgetting only the read history retains the exact source carrier, source-operation tape and returned Unit. -/
theorem source_preserved (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (requests : List Request)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
        (emitReads (base := RegistrationNativePlatformPublicAdapterLowSpec.Spec) requests)).run (before, history) = pure ((), before) := by
  rw [source_sequence, map_pure]

/-- The original secrecy ledger remains exactly unchanged by any finite list of these read queries. -/
theorem ledger_preserved (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (requests : List Request) (ledger : Ledger) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler (source := control) (KemSK := Unit)
      crypto codec serverKid bounds .P)
      (emitReads (base := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) requests)).run ledger =
    (fun value => (value, ledger)) <$>
      (emitReads (base := RegistrationNativePlatformPublicAdapterLowSpec.Spec) requests) := by
  induction requests with
  | nil => simp only [emitReads, simulateQ_pure, StateT.run_pure, map_pure]
  | cons request rest ih =>
      simp only [emitReads, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.read_step, bind_map_left]
      simp only [ih, ← bind_pure_comp, bind_assoc]

/-- The literal physical source read program returns exactly the same source carrier with only its chronological read history extended. -/
theorem physical_sequence (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (requests : List Request)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter
        (Tagged sharedTag hmac).view (Tagged sharedTag hmac).views
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter (Tagged sharedTag hmac) created))
        (emitReads (base := RegistrationNativePlatformPublicAdapterLowSpec.Spec) requests))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac) created owned (before, history)) =
    pure (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
      ((), RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac) created owned
        (before, requests.foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.1.1.1.1) prior) history))) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.program (Tagged sharedTag hmac) created owned
    (emitReads (base := RegistrationNativePlatformPublicAdapterLowSpec.Spec) requests) (before, history)
  rw [source_sequence, map_pure] at actual
  exact actual.symm

/-- The existing history erasure retains every actual physical source output, object, backend, platform value and operation-tape coordinate through these reads. -/
theorem physical_preserved (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (requests : List Request)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter
          (Tagged sharedTag hmac).view (Tagged sharedTag hmac).views
          (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter (Tagged sharedTag hmac) created))
          (emitReads (base := RegistrationNativePlatformPublicAdapterLowSpec.Spec) requests))
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac) created owned (before, history)) =
      pure (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
        (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
          ((), RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac) created owned (before, history)))) := by
  rw [physical_sequence, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.emitReads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.emitReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.emitReads_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.emitReads_nil

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.source_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.source_sequence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.source_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.source_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.ledger_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.ledger_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.physical_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.physical_sequence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.physical_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.physical_preserved
