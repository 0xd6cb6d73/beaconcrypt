-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks
/-! The actual raw frontend callback block tree retains actual tags and full local demand/seal traces. Its block flattening equals the global FrontEvent trace of the same answered query path, and literal source interpretation yields the existing executable warm block logger. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree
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
open Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl Traces)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent isBuild)
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
local notation "controller" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign
  selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key


def blockLog (blocks : List (Block n)) : List (Event n) := (blocks.map Prod.snd).flatten

noncomputable def frontendBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))
      (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))) := fun query before =>
  (fun result => (result.1.1,(result.1.2,before.2 ++ [(query,result.2)]))) <$>
    (simulateQ (traceImpl frontEvent) ((controller query).run before.1)).run []
local notation "raw" => frontendBlocks (n := n) setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
private def attach (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :=
  (before,blockLog before.2)
private noncomputable def twice := ((traceImpl (frontEvent (n := n) (KemSK := KemSK))).mapStateTBase raw).flattenStateT
omit primitive in
private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _
private theorem query_blocks (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    Prod.map id (attach mldsa) <$> (raw query).run before =
      (twice setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run (attach mldsa before) := by
  unfold twice attach
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [frontendBlocks, StateT.run, simulateQ_map, map_apply, Functor.map_map]
  have nested := program_double (frontEvent (n := n) (KemSK := KemSK)) ((controller query).run before.1) [] (blockLog before.2)
  simp only [StateT.run] at nested
  rw [nested]
  simp only [Functor.map_map, Prod.map_def, id_eq, blockLog, List.map_append, List.map_cons,
    List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append]
/-- Local full callback traces flatten to the full global observer on the same adaptive actual frontend query path. -/
theorem program_blocks (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    (simulateQ (traceImpl (frontEvent (n := n) (KemSK := KemSK)))
      ((simulateQ raw work).run before)).run (blockLog before.2) =
      (fun result => (result,blockLog result.2.2)) <$> (simulateQ raw work).run before := by
  have projected := map_run_simulateQ_eq_of_query_map_eq raw
    (twice setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
    (attach mldsa) (query_blocks setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work before
  have nested := simulateQ_mapStateTBase_run_eq_map_flattenStateT (traceImpl (frontEvent (n := n) (KemSK := KemSK))) raw work before (blockLog before.2)
  simpa only [twice, attach, Functor.map_map, Prod.map_def, id_eq] using nested.trans
    (congrArg (Functor.map (fun z : A × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) × List (Event n)) =>
      ((z.1,z.2.1),z.2.2))) projected.symm)

/-- Keep every frontend/source field while transposing the private callback block log. -/
def project (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) × Source n KemSK ProviderState) :=
  ((before.1.1,before.2),before.1.2)
private noncomputable def closed := ((actual).mapStateTBase raw).flattenStateT

/-- Literal source interpretation of the actual raw block logger is the executable warm block dictionary, with all full source state retained. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) × Source n KemSK ProviderState) :
    Prod.map id (project mldsa) <$>
      (closed setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before =
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
      setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run (project mldsa before) := by
  rcases before with ⟨⟨front,log⟩,state⟩
  unfold closed project
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [frontendBlocks, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked,
    StateT.run, simulateQ_map, map_apply, Functor.map_map, Prod.map_def, id_eq]

/-- Closing the entire actual raw block tree is exactly the adaptive warm block execution, retaining complete frontend, source and metadata state. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (log : List (Block n))
    (state : Source n KemSK ProviderState) :
    (fun result => (result.1.1,project mldsa (result.1.2,result.2))) <$>
      (simulateQ actual ((simulateQ raw work).run (front,log))).run state =
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
      setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run ((front,state),log) := by
  have projected := map_run_simulateQ_eq_of_query_map_eq
    (closed setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
      setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
    (project mldsa) (query_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work ((front,log),state)
  have nested := simulateQ_mapStateTBase_run_eq_map_flattenStateT actual raw work (front,log) state
  have mapped := congrArg (Functor.map (fun result => (result.1.1,project mldsa (result.1.2,result.2)))) nested
  simp only [closed, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta] at mapped projected
  exact mapped.trans projected

omit primitive in
private theorem trace_erases (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A) (log : List (Event n)) :
    Prod.fst <$> (simulateQ (traceImpl frontEvent) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    exact ih reply _

/-- Erasing actual raw callback metadata restores the entire original literal callback AST and frontend state. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    Prod.map id Prod.fst <$> (raw query).run before = (controller query).run before.1 := by
  simpa only [frontendBlocks, StateT.run, Functor.map_map, Prod.map_def, id_eq] using trace_erases ((controller query).run before.1) []

/-- Erasing raw block metadata preserves the entire original adaptive frontend AST before source interpretation. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    Prod.map id Prod.fst <$> (simulateQ raw work).run before = (simulateQ controller work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work before

/-- Supported global traces and actual callback metadata are observations of the same answered source path. -/
theorem same_events (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (result : (A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))) × List (Event n))
    (supported : result ∈ support ((simulateQ (traceImpl (frontEvent (n := n) (KemSK := KemSK)))
      ((simulateQ raw work).run (before,[]))).run [])) : blockLog result.1.2.2 = result.2 := by
  have sourceRun := program_blocks (n := n) setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work (before,[])
  change (simulateQ (traceImpl (frontEvent (n := n) (KemSK := KemSK))) ((simulateQ raw work).run (before,[]))).run [] = _ at sourceRun
  rw [sourceRun, support_map] at supported
  obtain ⟨reached, _possible, same⟩ := supported
  obtain ⟨resultEq,eventsEq⟩ := Prod.mk.inj same
  change reached = result.1 at resultEq
  simpa only [← resultEq] using eventsEq

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks (GoodBlock)
/-- Every supported raw actual callback sublog has its original source seal allowance and hidden-demand predecessor. -/
theorem query_good (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))
    (oldGood : ∀ block ∈ before.2, GoodBlock selectedSlot block)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)))
    (supported : result ∈ support ((raw query).run before)) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block := by
  simp only [frontendBlocks, StateT.run, support_map] at supported
  obtain ⟨traced,possible,rfl⟩ := supported
  have fresh := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.handler_block
    keyView failure allocation erased helper sign writer selectedSlot knownKeys placeholder setup checks wire mldsa selectedOwner selectedAccept publicPrekey
    reserveRegistration reservePeer reserveFrame query before.1 traced possible
  intro block member
  rcases List.mem_append.mp member with old | new
  · exact oldGood block old
  · rw [List.mem_singleton] at new
    rw [new]
    exact fresh

private theorem program_good_of (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))
    (oldGood : ∀ block ∈ before.2, GoodBlock selectedSlot block)
    (result : A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)))
    (supported : result ∈ support ((simulateQ raw work).run before)) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    exact oldGood
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle,first,later⟩ := supported
    exact ih middle.1 middle.2
      (query_good setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query before oldGood middle first) later

/-- The complete actual raw callback block tree derives all source-valid block facts internally from an empty log. -/
theorem program_good (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (result : A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)))
    (supported : result ∈ support ((simulateQ raw work).run (before,[]))) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block :=
  program_good_of setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work (before,[]) (fun _ member => by cases member) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.blockLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.blockLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.frontendBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.frontendBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_blocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.same_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.same_events

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_good
