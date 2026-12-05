-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks
/-! The executable callback block logger is inserted before any checked or private interpretation. Erasing its metadata recovers the literal original Word AST and every source query, rather than only an outcome distribution. Actual checked interpretation produces exactly the tagged Word dictionary of the adaptive native/Word audit source transport, with all callback tags, full source state and failures retained. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
open RegistrationNativeSecretWordMessage (Message eval)
open RegistrationNativeSecretWordCheckedFrontend (Spec PlainSpec erase implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace (demandEvent demands)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock)
variable {n : Nat} {KemSK A : Type}
private theorem trace_erases (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) A) :
    Prod.fst <$> (simulateQ (traceImpl demandEvent) work).run [] = work := by
  have projected := congrArg (Functor.map Prod.fst)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.program_source work RegistrationNativeSecretWordFrontendTrace.initial)
  simp only [Functor.map_map, Prod.map_def, id_eq] at projected
  rw [RegistrationNativeSecretWordFrontendTrace.program_erase] at projected
  simpa only [RegistrationNativeSecretWordFrontendTrace.initial, demands, List.filterMap_nil] using projected.symm
open PqxdhServerAuthExperiment (Setup Checks)
variable {I Platform E : Type} {base : OracleSpec I}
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

local notation "controller" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
noncomputable def rawBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock)
      (OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK))) :=
  fun query before => (fun traced => (traced.1.1, (traced.1.2, before.2 ++ [(query, traced.2)]))) <$>
    (simulateQ (traceImpl demandEvent) ((controller query).run before.1)).run []
/-- Erasing callback metadata recovers the literal original Word AST, retaining every query and complete frontend poststate. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    Prod.map id Prod.fst <$>
      (rawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before = (controller query).run before.1 := by
  simpa only [rawBlocks, StateT.run, Functor.map_map, Prod.map_def, id_eq] using trace_erases ((controller query).run before.1)

/-- The complete metadata projection leaves the original adaptive Word query tree unchanged. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    Prod.map id Prod.fst <$>
      (simulateQ (rawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before = (simulateQ controller work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer) work before
variable (candidate : PqxdhKemIndCca.MlKemSharedSecret) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes)
local notation "protected" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
local notation "formedInput" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar
/-- The executable raw block logger has exactly the checked Word source dictionary, with every tag and source effect retained. -/
theorem query_checked (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    simulateQ (erase ∘ₛ implementation setup.source protected candidate formedInput)
      ((rawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.wordBlocks (n := n)
        setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar query).run before := by
  simp only [rawBlocks, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.wordBlocks,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.wordTrace, StateT.run, simulateQ_map]
/-- Checked interpretation retains every callback block through the complete adaptive current Word tree. -/
theorem program_checked (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    simulateQ (erase ∘ₛ implementation setup.source protected candidate formedInput)
      ((simulateQ (rawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.wordBlocks (n := n)
        setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar) work).run before := by
  have dictionaries :
      (erase ∘ₛ implementation setup.source protected candidate formedInput).mapStateTBase
        (rawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer) =
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.wordBlocks (n := n)
          setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer candidate seed scalar := by
    funext query state
    exact query_checked setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer candidate seed scalar query state
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.query_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.query_checked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_checked
