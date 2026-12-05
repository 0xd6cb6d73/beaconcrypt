-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedTraceNative
/-! The executable platform callback logger retains actual typed callback tags and their own demand sublogs before any source interpretation. The real public-coin embedding gives exactly the existing native block observer on the entire adaptive program. Erasing only metadata recovers the original literal platform AST and full frontend state. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks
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

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace (platformDemand)
noncomputable def platformBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
      (OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK))) := fun query before =>
  (fun traced => (traced.1.1, (traced.1.2, before.2 ++ [(query, traced.2)]))) <$>
    (simulateQ (traceImpl platformDemand) ((controller query).run before.1)).run []

/-- The real coin embedding transports each actual typed platform block to the existing native block observer with identical tags, demand sublogs and full state. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
      ((platformBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before) =
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
      setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before := by
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_project ((controller query).run before.1)
  have mapped := congrArg (Functor.map (fun traced => (traced.1.1, (traced.1.2, before.2 ++ [(query, traced.2)])))) projected
  simpa only [platformBlocks, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks,
    StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using mapped.symm
/-- The whole adaptive typed callback program retains exactly the existing native blocks under the real public-coin embedding. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
      ((simulateQ (platformBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before) =
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
      setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before := by
  have dictionaries : RegistrationNativePlatformPublicCoinEmbedding.embed.mapStateTBase
      (platformBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
        setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer := by
    funext query state
    exact query_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query state
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries]

omit primitive in
private theorem trace_erases (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A) (log : List RegistrationNativeRelatedFamily.Message) :
    Prod.fst <$> (simulateQ (traceImpl platformDemand) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    exact ih reply _

/-- Erasing only the actual callback metadata recovers the literal platform callback and its entire frontend poststate. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    Prod.map id Prod.fst <$>
      (platformBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before = (controller query).run before.1 := by
  simpa only [platformBlocks, StateT.run, Functor.map_map, Prod.map_def, id_eq] using trace_erases ((controller query).run before.1) []

/-- The complete adaptive metadata erasure is the original literal platform AST, including every source query and state transition. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    Prod.map id Prod.fst <$>
      (simulateQ (platformBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer) work).run before = (simulateQ controller work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.platformBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.platformBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.program_erases
