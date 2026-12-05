-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory
/-! Callback snapshot metadata follows the same concrete hidden/native source projection. This preserves each actual prestate, reply and poststate through adaptive execution. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativePlatformSecretWordOrdinary (State evaluate)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (route : RawCtxServerRouting.SenderDecoder) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)


open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource (project)
local notation "wordTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.wordTyped
  setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
local notation "nativeTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped
  setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step)
local notation "wordFull" => RegistrationNativeFullCompiler.handler setup.source.crypto wire
local notation "WordFullState" => RegistrationNativeLedger.State × (State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK)
/-- Project only the recorded states of a literal callback, retaining its query and dependent reply. -/
def mapStep {S T : Type} (observe : S → T) (step : Step S) : Step T :=
  ⟨step.query, step.reply, observe step.before, observe step.after⟩
/-- Preserve the original full ledger and map each same-run callback snapshot to its native states. -/
def snapshotProject (before : WordFullState × List (Step WordFullState)) :=
  (Prod.map id (project source candidate) before.1,
    before.2.map (mapStep (Prod.map id (project source candidate))))
/-- Every recorded actual callback has exactly the same native prestate, reply and poststate. -/
theorem query_source (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain) (before : WordFullState × List (Step WordFullState)) :
    Prod.map id (snapshotProject source candidate) <$>
      ((RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler (wordFull serverKeyId bounds wordTyped)) query).run before =
      ((RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler (wordFull serverKeyId bounds nativeTyped)) query).run
        (snapshotProject source candidate before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.full_query
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
    serverKeyId bounds query before.1
  have mapped := congrArg (Functor.map (fun result => (result.1, (result.2,
    before.2.map (mapStep (Prod.map id (project source candidate))) ++
      [⟨query, result.1, Prod.map id (project source candidate) before.1, result.2⟩])))) actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler,
    snapshotProject, mapStep, StateT.run, Functor.map_map, Prod.map_def, id_eq,
    List.map_append, List.map_cons, List.map_nil] using mapped
/-- Every adaptive recorded native history is the projection of the same actual hidden symbolic history. -/
theorem program_source (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativeInterface.FullSpec A) (before : WordFullState × List (Step WordFullState)) :
    Prod.map id (snapshotProject source candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler (wordFull serverKeyId bounds wordTyped)) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler (wordFull serverKeyId bounds nativeTyped)) work).run
        (snapshotProject source candidate before) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (snapshotProject source candidate)
    (query_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
      serverKeyId bounds) work before
#guard_full_output_values snapshotProject includes [mapStep, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project]
#guard_full_output_values query_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.full_query]
#guard_full_output_values program_source includes [query_source]
#guard_full_output_values mapStep excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values snapshotProject excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values query_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values program_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.mapStep' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.mapStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.snapshotProject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.snapshotProject

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.program_source
