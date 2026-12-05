-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
/-! Actual callback demand sublogs equal the complete chronological demand view of the same adaptive Word execution. Double observation forwards each answered query unchanged; no trace correspondence is assumed by callers. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
section Generic
variable {I Ev A : Type} {spec : OracleSpec I}
variable (event : (q : spec.Domain) → spec.Range q → Option Ev)
private def doubled : QueryImpl spec (StateT (List Ev × List Ev) (OracleComp spec)) :=
  ((traceImpl event).mapStateTBase (traceImpl event)).flattenStateT
private theorem bind_apply {S X Y : Type} (work : StateT S (OracleComp spec) X)
    (next : X → StateT S (OracleComp spec) Y) (before : S) :
    (work >>= next) before = (do let reached ← work before; next reached.1 reached.2) := rfl
private theorem pure_apply {S X : Type} (value : X) (before : S) :
    (pure value : StateT S (OracleComp spec) X) before = pure (value, before) := rfl
private theorem query_double (first second : List Ev) (q : spec.Domain) (log : List Ev) :
    Prod.map id (fun events => (first ++ events, second ++ events)) <$>
      (traceImpl event q).run log =
      (doubled event q).run (first ++ log, second ++ log) := by
  unfold doubled
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [traceImpl, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    bind_apply, pure_apply, map_bind, map_pure, bind_assoc, pure_bind, Prod.map_def, id_eq, List.append_assoc]


/-- Two observers see the same answered queries, including every optional failure continuation. -/
private theorem program_double (work : OracleComp spec A) (first second : List Ev) :
    (simulateQ (traceImpl event) ((simulateQ (traceImpl event) work).run first)).run second =
      (fun result => ((result.1, first ++ result.2), second ++ result.2)) <$>
        (simulateQ (traceImpl event) work).run [] := by
  have projected := map_run_simulateQ_eq_of_query_map_eq (traceImpl event) (doubled event)
    (fun events => (first ++ events, second ++ events)) (query_double event first second) work []
  have nested := simulateQ_mapStateTBase_run_eq_map_flattenStateT (traceImpl event) (traceImpl event) work first second
  simp only [List.append_nil] at projected
  simpa only [doubled, Functor.map_map, Prod.map_def, id_eq] using nested.trans
    (congrArg (Functor.map (fun z : A × (List Ev × List Ev) => ((z.1, z.2.1), z.2.2))) projected.symm)


end Generic
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace (demandEvent demands)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks (rawBlocks)
open Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core

def blockLog (blocks : List WordBlock) : List Message := (blocks.map Prod.snd).flatten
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

local notation "controller" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "raw" => rawBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
private def attach (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :=
  (before, blockLog before.2)
private noncomputable def twice := ((traceImpl (demandEvent (n := n) (KemSK := KemSK))).mapStateTBase raw).flattenStateT
omit primitive in
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S X Y : Type}
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _
private theorem query_blocks (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    Prod.map id (attach source) <$> (raw query).run before =
      (twice setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run (attach source before) := by
  unfold twice attach
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [rawBlocks, StateT.run, simulateQ_map, map_apply, Functor.map_map]
  have nested := program_double (demandEvent (n := n) (KemSK := KemSK)) ((controller query).run before.1) [] (blockLog before.2)
  simp only [StateT.run] at nested
  rw [nested]
  simp only [Functor.map_map, Prod.map_def, id_eq, blockLog, List.map_append, List.map_cons,
    List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append]


/-- The complete actual callback metadata records exactly the demands of the same query path. -/
theorem program_blocks (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    (simulateQ (traceImpl (demandEvent (n := n) (KemSK := KemSK)))
      ((simulateQ raw work).run before)).run (blockLog before.2) =
      (fun result => (result, blockLog result.2.2)) <$> (simulateQ raw work).run before := by
  have projected := map_run_simulateQ_eq_of_query_map_eq raw
    (twice setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
    (attach source) (query_blocks setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) work before
  have nested := simulateQ_mapStateTBase_run_eq_map_flattenStateT (traceImpl (demandEvent (n := n) (KemSK := KemSK))) raw work before (blockLog before.2)
  simpa only [twice, attach, Functor.map_map, Prod.map_def, id_eq] using nested.trans
    (congrArg (Functor.map (fun z : A × ((RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) × List Message) =>
      ((z.1, z.2.1), z.2.2))) projected.symm)

/-- Projecting the real chronological observer gives exactly every local demand occurrence, in callback order. -/
theorem chronological_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform) :
    Prod.map id demands <$>
      RegistrationNativeSecretWordFrontendTrace.program ((simulateQ raw work).run (before, [])) =
      (fun result => (result, blockLog result.2.2)) <$> (simulateQ raw work).run (before, []) := by
  have observed := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.program_source
    ((simulateQ raw work).run (before, [])) RegistrationNativeSecretWordFrontendTrace.initial
  have blocks := program_blocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer work (before, [])
  simpa only [RegistrationNativeSecretWordFrontendTrace.program, RegistrationNativeSecretWordFrontendTrace.initial,
    demands, List.filterMap_nil, blockLog, List.map_nil, List.flatten_nil] using observed.trans blocks

/-- Supported chronological and callback demand views are from the same answered query path. -/
theorem same_demands (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform)
    (result : (A × (RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock)) × RegistrationNativeSecretWordFrontendTrace.State)
    (supported : result ∈ support (RegistrationNativeSecretWordFrontendTrace.program ((simulateQ raw work).run (before, [])))) :
    blockLog result.1.2.2 = demands result.2 := by
  have mapped := Set.mem_image_of_mem (Prod.map id demands) supported
  rw [← support_map, chronological_source] at mapped
  rw [support_map] at mapped
  obtain ⟨reached, _possible, equal⟩ := mapped
  obtain ⟨same, matched⟩ := Prod.mk.inj equal
  change reached = result.1 at same
  simpa only [← same] using matched


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.blockLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.blockLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.program_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.program_blocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.chronological_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.chronological_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.same_demands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.same_demands
