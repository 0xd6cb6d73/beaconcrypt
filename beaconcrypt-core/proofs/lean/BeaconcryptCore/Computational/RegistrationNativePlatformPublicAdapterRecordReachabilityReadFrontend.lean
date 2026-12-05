-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original full high-mode source runner supports finite ignored reads at original public query boundaries. Forward history projection preserves the complete ledger, actual source carrier and source-operation tape; actual execution retains the entire chronological read history. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend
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


open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads source_sequence ledger_preserved)
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave (interleave)
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

/-- The original full-ledger read-capable high source runner retains the actual chronological history. -/
noncomputable def runFrom (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (serverKid : U64) (ledger : Ledger) (work : OracleComp (Full + ReadSpec) A)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler
      (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P) work).run ledger)).run (before, history)

/-- High-source bind keeps the preceding actual ledger, source carrier and read history. -/
theorem run_bind (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (serverKid : U64) (ledger : Ledger) (work : OracleComp (Full + ReadSpec) A) (next : A → OracleComp (Full + ReadSpec) B)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    runFrom sharedTag hmac created owned bounds serverKid ledger (work >>= next) before history = (do
      let prior ← runFrom sharedTag hmac created owned bounds serverKid ledger work before history
      runFrom sharedTag hmac created owned bounds serverKid prior.1.2 (next prior.1.1) prior.2.1 prior.2.2) := by
  simp only [runFrom, simulateQ_bind, StateT.run_bind]

/-- A finite list of actual read attempts leaves the incoming full ledger and source carrier unchanged and records every reply. -/
theorem run_reads (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (serverKid : U64) (ledger : Ledger) (requests : List Request)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    runFrom sharedTag hmac created owned bounds serverKid ledger (emitReads (base := Full) requests) before history =
      pure (((), ledger), (before, requests.foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
        (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.1.1.1.1) prior) history)) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  simp only [runFrom, ledger_preserved, simulateQ_map, StateT.run_map, source_sequence, map_pure]

private theorem handler_embed (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler (source := control) (KemSK := Unit)
      crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P ∘ₛ
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed .P =
    (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec).mapStateTBase
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P) := by
  funext query ledger
  rw [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed, simulateQ_spec_query]
  rfl

/-- An original high query tree, with any incoming ledger, projects to its exact original logged source run. -/
theorem original_erasure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (serverKid : U64) (ledger : Ledger) (work : OracleComp Full A)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1)) <$>
      runFrom sharedTag hmac created owned bounds serverKid ledger
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed .P) work) before history =
    (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
        (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P) work).run ledger)).run before := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  unfold runFrom
  rw [← QueryImpl.simulateQ_compose, handler_embed, ← QueryImpl.simulateQ_mapStateTBase_run]
  exact RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.no_reads sharedTag hmac created owned _ before history

/-- Inserting ignored reads at original high-query boundaries preserves the actual complete ledger, original source carrier and source-operation tape; only the retained read history may differ. -/
theorem source_erasure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (serverKid : U64) (ledger : Ledger) (beforeQuery atReturn : Nat → List Request)
    (work : OracleComp Full A) (cursor : Nat)
    (before : Base (n := n) sharedTag hmac created owned) (history : History) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1)) <$>
      runFrom sharedTag hmac created owned bounds serverKid ledger
        (interleave beforeQuery atReturn work cursor) before history =
    (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
        (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P) work).run ledger)).run before := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  induction work using OracleComp.inductionOn generalizing cursor ledger before history with
  | pure value =>
      simp only [interleave, OracleComp.construct_pure]
      rw [run_bind, run_reads]
      simp only [pure_bind, runFrom, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [interleave, OracleComp.construct_query_bind, run_bind, run_reads, pure_bind, map_bind]
      have queryEq : ((Full + ReadSpec).query (.inl query) : OracleComp (Full + ReadSpec) _) =
          simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := control) (KemSK := Unit) .P)
            (Full.query query) := rfl
      rw [queryEq]
      conv_lhs =>
        arg 2
        ext prior
        tactic => exact ih prior.1.1 prior.1.2 (cursor + 1) prior.2.1 prior.2.2
      have coupled := original_erasure sharedTag hmac created owned bounds serverKid ledger (Full.query query) before
        (List.foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.1.1.1.1) prior)
          history (beforeQuery cursor))
      have bound := congrArg (fun distribution : ProbComp (((Full.Range query) × Ledger) × Base (n := n) sharedTag hmac created owned) =>
        distribution >>= fun prior =>
          (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
            ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
              (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P)
              (next prior.1.1)).run prior.1.2)).run prior.2) coupled
      convert bound using 1 <;> simp only [bind_map_left, simulateQ_bind, StateT.run_bind]; rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.runFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.runFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.run_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.run_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.run_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.run_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.original_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.original_erasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.source_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.source_erasure
