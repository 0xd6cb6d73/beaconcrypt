-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree
import BeaconcryptCore.Computational.PqxdhEnvironmentForward
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks
/-! Trusted markers pass through the actual frontend callback block tree without changing its replies, state or retained callback tags. The global tracked FrontEvent observer equals the flattening of those actual blocks on the same source paths. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree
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



open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks (trackerEvent)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree (blockLog)
local notation "front" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.frontendBlocks (n := n)
  setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
noncomputable def handler := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front
local notation "marked" => handler (n := n) setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder

omit primitive in
/-- The actual frontend forwarding query retains exactly its answered FrontEvent and all marker semantics. -/
theorem forward_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain) (log : List (Event n)) :
    simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((traceImpl frontEvent query).run log) =
    (simulateQ (traceImpl trackerEvent) (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward query)).run log := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward, traceImpl, trackerEvent,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run]
  rfl

omit primitive in
/-- Forwarding the literal adaptive frontend work preserves its complete answered event trace. -/
theorem forward_program {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (log : List (Event n)) :
    simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((simulateQ (traceImpl frontEvent) work).run log) =
    (simulateQ (traceImpl trackerEvent) (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run log := by
  have dictionaries : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward.mapStateTBase (traceImpl (frontEvent (n := n) (KemSK := KemSK))) =
      traceImpl trackerEvent ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward := by
    funext query before
    exact forward_query query before
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries, QueryImpl.simulateQ_compose]

omit primitive in
private theorem bind_apply {M : Type → Type} [Monad M] {S X Y : Type}
    (work : StateT S M X) (next : X → StateT S M Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
omit primitive in
private theorem pure_apply {M : Type → Type} [Monad M] {S X : Type} (value : X) (before : S) :
    (pure value : StateT S M X) before = pure (value,before) := rfl

private theorem query_events (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    (simulateQ (traceImpl (trackerEvent (n := n) (KemSK := KemSK))) ((marked query).run before)).run (blockLog before.2) =
      (fun result => (result,blockLog result.2.2)) <$> (marked query).run before := by
  cases query with
  | inl query =>
    change (simulateQ (traceImpl (trackerEvent (n := n) (KemSK := KemSK)))
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((front query).run before))).run (blockLog before.2) =
      (fun result => (result,blockLog result.2.2)) <$>
        simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((front query).run before)
    rw [← forward_program]
    have sourceRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_blocks (n := n)
      setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      (RegistrationNativeRawAdapter.TypedSpec.query query) before
    simp only [simulateQ_spec_query] at sourceRun
    have forwarded := congrArg (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward) sourceRun
    simpa only [simulateQ_map, StateT.run] using forwarded
  | inr active =>
    simp only [handler, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler, StateT.run,
      simulateQ_bind, simulateQ_spec_query, traceImpl, trackerEvent, simulateQ_pure, bind_apply, pure_apply,
      map_bind, map_pure, bind_assoc, pure_bind, List.append_nil, Option.toList_none]
private def attach (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :=
  (before,blockLog before.2)
private noncomputable def twice := ((traceImpl (trackerEvent (n := n) (KemSK := KemSK))).mapStateTBase marked).flattenStateT
private theorem query_attach (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    Prod.map id (attach mldsa) <$> (marked query).run before =
      (twice setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run (attach mldsa before) := by
  unfold twice attach
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, query_events]
  simp only [Functor.map_map, Prod.map_def, id_eq]

/-- The global tracker-interface event observer is precisely the retained actual callback block flattening on the whole adaptive marked program. -/
theorem program_blocks (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    (simulateQ (traceImpl (trackerEvent (n := n) (KemSK := KemSK)))
      ((simulateQ marked work).run before)).run (blockLog before.2) =
      (fun result => (result,blockLog result.2.2)) <$> (simulateQ marked work).run before := by
  have projected := map_run_simulateQ_eq_of_query_map_eq marked
    (twice setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
    (attach mldsa) (query_attach setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work before
  have nested := simulateQ_mapStateTBase_run_eq_map_flattenStateT (traceImpl (trackerEvent (n := n) (KemSK := KemSK))) marked work before (blockLog before.2)
  simpa only [twice, attach, Functor.map_map, Prod.map_def, id_eq] using nested.trans
    (congrArg (Functor.map (fun z : A × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) × List (Event n)) =>
      ((z.1,z.2.1),z.2.2))) projected.symm)

/-- Actual retained block metadata and the full marker-interface observer agree on every supported path. -/
theorem same_events (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (result : (A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))) × List (Event n))
    (supported : result ∈ support ((simulateQ (traceImpl (trackerEvent (n := n) (KemSK := KemSK)))
      ((simulateQ marked work).run (before,[]))).run [])) : blockLog result.1.2.2 = result.2 := by
  have sourceRun := program_blocks (n := n) setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work (before,[])
  change (simulateQ (traceImpl (trackerEvent (n := n) (KemSK := KemSK))) ((simulateQ marked work).run (before,[]))).run [] = _ at sourceRun
  rw [sourceRun, support_map] at supported
  obtain ⟨reached,_possible,same⟩ := supported
  obtain ⟨resultEq,eventsEq⟩ := Prod.mk.inj same
  change reached = result.1 at resultEq
  simpa only [← resultEq] using eventsEq

/-- Removing only the raw callback metadata recovers the original marked frontend callback and all local source state. -/
theorem query_erases (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    Prod.map id Prod.fst <$> (marked query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler controller query).run before.1 := by
  cases query with
  | inl query =>
    change Prod.map id Prod.fst <$>
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((front query).run before) =
        simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((controller query).run before.1)
    have sourceRun := congrArg (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_erases (n := n)
        setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query before)
    simpa only [simulateQ_map] using sourceRun
  | inr active =>
    simp only [handler, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler, StateT.run,
      map_bind, map_pure, Prod.map_def, id_eq]

/-- The whole marked metadata program erases to the exact original marked frontend AST before any source interpreter. -/
theorem program_erases (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    Prod.map id Prod.fst <$> (simulateQ marked work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler controller) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work before

/-- Erasing only trusted markers leaves the literal raw frontend callback block tree and its original typed program. -/
theorem compile_source (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)) :
    simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget ((simulateQ marked work).run before) =
      (simulateQ front (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run before :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile_erases front work before

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks (GoodBlock)
/-- Real callbacks retain their source-valid actual block; trusted markers leave that block list unchanged. -/
theorem query_good (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))
    (oldGood : ∀ block ∈ before.2, GoodBlock selectedSlot block)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Range query ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)))
    (supported : result ∈ support ((marked query).run before)) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block := by
  cases query with
  | inl query =>
    change result ∈ support (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((front query).run before)) at supported
    have original := PqxdhDeploymentEnvironment.support_simulateQ_subset
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((front query).run before) supported
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.query_good
      setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query before oldGood result original
  | inr active =>
    simp only [handler, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler, StateT.run,
      mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨_reply,_called,same⟩ := supported
    rcases same with rfl
    exact oldGood

private theorem program_good_of (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n))
    (oldGood : ∀ block ∈ before.2, GoodBlock selectedSlot block)
    (result : A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)))
    (supported : result ∈ support ((simulateQ marked work).run before)) :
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

/-- Every retained actual callback block of the entire marked source program satisfies the original source facts, without any caller run condition. -/
theorem program_good (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (result : A × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × List (Block n)))
    (supported : result ∈ support ((simulateQ marked work).run (before,[]))) :
    ∀ block ∈ result.2.2, GoodBlock selectedSlot block :=
  program_good_of setup wire sign checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work (before,[]) (fun _ member => by cases member) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.forward_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.forward_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.forward_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.forward_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_blocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.same_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.same_events

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.compile_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.compile_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.query_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.query_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_good
