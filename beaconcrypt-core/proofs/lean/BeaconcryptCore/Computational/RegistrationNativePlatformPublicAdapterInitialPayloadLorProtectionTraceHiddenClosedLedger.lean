-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource
import BeaconcryptCore.Computational.RegistrationNativeFullCompiler
/-! The exact raw parser and original public ledger retain every callback, secrecy/fresh draw and failure poststate under actual hidden-source projection. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger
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
/-- Literal raw parsing and all malformed-input outcomes preserve the same actual hidden source. -/
theorem raw_query (query : RegistrationNativeInterface.Spec.Domain)
    (before : State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) :
    Prod.map id (project source candidate) <$> ((RegistrationNativeRawAdapter.handler wire wordTyped) query).run before =
      ((RegistrationNativeRawAdapter.handler wire nativeTyped) query).run (project source candidate before) := by
  simpa only [RegistrationNativeRawAdapter.handler, QueryImpl.apply_compose] using
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.program_source
      setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
      (RegistrationNativeRawAdapter.adapter wire query) before
/-- The original full ledger keeps every actual public entry, hidden/fresh draw and failed source poststate. -/
theorem full_query (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.FullSpec.Domain)
    (before : RegistrationNativeLedger.State × (State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK)) :
    Prod.map id (Prod.map id (project source candidate)) <$>
      ((RegistrationNativeFullCompiler.handler setup.source.crypto wire serverKeyId bounds wordTyped) query).run before =
      ((RegistrationNativeFullCompiler.handler setup.source.crypto wire serverKeyId bounds nativeTyped) query).run
        (Prod.map id (project source candidate) before) := by
  rcases before with ⟨ledger, current⟩
  have rawProgram := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativeRawAdapter.handler wire wordTyped) (RegistrationNativeRawAdapter.handler wire nativeTyped)
    (project source candidate)
    (raw_query setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge)
    ((RegistrationNativeLedger.handler setup.source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds query).run ledger) current
  simpa only [RegistrationNativeFullCompiler.handler, RegistrationNativeLedger.interpreted,
    QueryImpl.flattenStateT_mapStateTBase_apply_run, Functor.map_map, Prod.map_def, id_eq] using
      congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) rawProgram
/-- Adaptive original public ledger execution retains the same transcript and full actual hidden state. -/
theorem full_program (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativeInterface.FullSpec A)
    (before : RegistrationNativeLedger.State × (State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK)) :
    Prod.map id (Prod.map id (project source candidate)) <$>
      (simulateQ (RegistrationNativeFullCompiler.handler setup.source.crypto wire serverKeyId bounds wordTyped) work).run before =
      (simulateQ (RegistrationNativeFullCompiler.handler setup.source.crypto wire serverKeyId bounds nativeTyped) work).run
        (Prod.map id (project source candidate) before) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (Prod.map id (project source candidate))
    (full_query setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
      serverKeyId bounds) work before
/-- The exact original full runner in every observation mode retains its result, public ledger and complete native poststate. -/
theorem run_source (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (before : State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) :
    Prod.map id (Prod.map id (project source candidate)) <$>
      RegistrationNativeFullCompiler.run setup.source.crypto wire serverKeyId bounds wordTyped mode work before =
      RegistrationNativeFullCompiler.run setup.source.crypto wire serverKeyId bounds nativeTyped mode work
        (project source candidate before) := by
  exact full_program setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge
    serverKeyId bounds (RegistrationNativeInterface.asModeO mode work) (RegistrationNativeLedger.empty, before)
#guard_full_output_values raw_query includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.program_source]
#guard_full_output_values raw_query excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values full_query includes [raw_query]
#guard_full_output_values full_query excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values full_program includes [full_query]
#guard_full_output_values full_program excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values run_source includes [full_program]
#guard_full_output_values run_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.raw_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.raw_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.full_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.full_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.full_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.full_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.run_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedLedger.run_source
