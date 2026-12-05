-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedTraceNative
/-! The candidate-free native callback block logger records each literal typed callback and its actual demand occurrences before checked interpretation. Its metadata projection recovers the entire original native AST and every source call. The current checked Unit-audit source transports this native block program to the symbolic raw Word block program with identical tags, evaluated demand sublogs and complete frontend/platform state, including all optional failures. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordCheckedFrontend (PlainSpec erase native)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (NativeBlock)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand (nativeDemands)
variable {n : Nat} {KemSK A : Type}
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


local notation "controller" => RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
noncomputable def nativeRawBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
      (OracleComp (RegistrationNativePublicFrontend.Spec n KemSK))) := fun query before =>
  (fun traced => (traced.1.1, (traced.1.2, before.2 ++ [(query, nativeDemands traced.2)]))) <$>
    (simulateQ RegistrationNativeG2Trace.handler
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1))).run RegistrationNativeG2Trace.initial
/-- Dropping only block metadata restores every literal native frontend query and the whole frontend poststate. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    Prod.map id Prod.fst <$>
      (nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before =
      simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1) := by
  simpa only [nativeRawBlocks, StateT.run, Functor.map_map, Prod.map_def, id_eq] using
    RegistrationNativeG2Trace.program_erase
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1)) RegistrationNativeG2Trace.initial

/-- The complete candidate-free native block logger retains the original adaptive native AST and all source calls. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    Prod.map id Prod.fst <$>
      (simulateQ (nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before =
      simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ controller work).run before.1) := by
  have same := map_run_simulateQ_eq_of_query_map_eq
    (nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer) (RegistrationNativePlatformPublicCoinEmbedding.embed.mapStateTBase controller) Prod.fst
    (fun query state => query_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer query state) work before
  rw [← QueryImpl.simulateQ_mapStateTBase_run] at same
  exact same

variable (candidate : PqxdhKemIndCca.MlKemSharedSecret) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes)
local notation "protected" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
local notation "formedInput" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar
/-- The actual native block logger has the exact current checked-audit interpretation, with its callback tags retained. -/
theorem query_checked (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    simulateQ (erase ∘ₛ native setup.source protected candidate formedInput)
      ((nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.nativeBlocks (n := n)
        setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar query).run before := by
  change _ = (fun observed => (observed.1.1, (observed.1.2,
    before.2 ++ [(query, nativeDemands observed.2)]))) <$>
      (simulateQ (RegistrationNativeSecretWordCheckedTrace.handler candidate)
        (simulateQ (native setup.source protected candidate formedInput)
          (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1)))).run
        RegistrationNativeG2Trace.initial
  have traced := RegistrationNativeSecretWordCheckedTraceNative.program_source setup.source protected candidate formedInput
    (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1)) RegistrationNativeG2Trace.initial
  have mapped := congrArg (Functor.map (fun observed => (observed.1.1, (observed.1.2,
    before.2 ++ [(query, nativeDemands observed.2)])))) traced
  simpa only [nativeRawBlocks, StateT.run, simulateQ_map] using mapped

/-- The entire adaptive native block tree has the exact current checked-audit source, with its actual tags retained. -/
theorem program_checked (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    simulateQ (erase ∘ₛ native setup.source protected candidate formedInput)
      ((simulateQ (nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.nativeBlocks (n := n)
        setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar) work).run before := by
  have dictionaries :
      (erase ∘ₛ native setup.source protected candidate formedInput).mapStateTBase
        (nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer) =
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.nativeBlocks (n := n)
          setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer candidate seed scalar := by
    funext query state
    exact query_checked setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer candidate seed scalar query state
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries]
/-- The actual native and symbolic callback block programs retain their same evaluated tags and demands through current checked interpretation. -/
theorem tagged_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform ×
      List RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.WordBlock) :
    simulateQ (erase ∘ₛ native setup.source protected candidate formedInput)
      ((simulateQ (nativeRawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.evaluate candidate before)) =
      Prod.map id (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.evaluate candidate) <$>
        simulateQ (erase ∘ₛ RegistrationNativeSecretWordCheckedFrontend.implementation setup.source protected candidate formedInput)
          ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks (n := n)
            setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
            erased helper writer) work).run before) := by
  rw [program_checked, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_checked]
  exact (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.program_source
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer candidate seed scalar work before).symm
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.query_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.query_checked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_checked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.tagged_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.tagged_source
