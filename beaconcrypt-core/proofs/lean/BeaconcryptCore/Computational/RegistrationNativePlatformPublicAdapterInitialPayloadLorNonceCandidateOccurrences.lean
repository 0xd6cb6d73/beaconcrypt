-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace
/-! An executable logger records each actual corrected typed callback, its demand sublog and the charge computed from its actual prestate. Its metadata erases exactly to the original full execution. Every Server atom-demand occurrence is funded by that invocation’s moved token, before transcript AD hashing and all later failures; a cold adaptive execution therefore has at most one such occurrence. Two distinct positions of this actual Server demand log cannot both carry the opaque atom. No callback correspondence, distinct-handle condition, successful publication or caller execution law is assumed. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl Traces)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace (demandEvent)
variable {n : Nat} {KemSK A : Type}
private theorem trace_erases (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) A) (log : List Message) :
    Prod.fst <$> (simulateQ (traceImpl demandEvent) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, bind_map_left, map_bind, bind_pure_comp]
    exact bind_congr (fun reply => ih reply _)
private theorem interpreted_trace_erases {J Private : Type} {queries : OracleSpec J}
    (implementation : QueryImpl (RegistrationNativeSecretWordInterface.Spec n KemSK) (StateT Private (OracleComp queries)))
    (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) A) (log : List Message) (before : Private) :
    Prod.map Prod.fst id <$> (simulateQ implementation ((simulateQ (traceImpl demandEvent) work).run log)).run before =
      (simulateQ implementation work).run before := by
  have erased := congrArg (fun tree => (simulateQ implementation tree).run before) (trace_erases work log)
  simpa only [simulateQ_map, StateT.run_map, Prod.map_def, id_eq] using erased

open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordAtomServerCredit (credit cost)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit (State core typed charged)
variable {I Platform E : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (route : RawCtxServerRouting.SenderDecoder) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
local notation "controller" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks canonical source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "native" => RegistrationNativeSecretWordInterpreter.handler setup canonical route sign input inside provider
local notation "runTyped" => typed setup checks wire source route sign input inside selected pairs publicKey challenge
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

structure Block where
  tag : RegistrationNativeRawAdapter.TypedSpec.Domain
  entries : List Message
  charge : Nat

def serverEntries (block : Block) : List Message :=
  match block.tag with
  | .inr (.build _ _) => block.entries
  | _ => []
def serverLog (blocks : List Block) : List Message := (blocks.map serverEntries).flatten
omit primitive in
private theorem serverLog_append (before : List Block) (block : Block) :
    serverLog (before ++ [block]) = serverLog before ++ serverEntries block := by
  simp only [serverLog, List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]

noncomputable def handler : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (State n KemSK Platform source × List Block) (OracleComp Combined)) := fun query before =>
  (fun reached => (reached.1.1.1, ((reached.1.1.2, reached.2),
    before.2 ++ [⟨query, reached.1.2, cost query (core source before.1)⟩]))) <$>
    (simulateQ native
      ((simulateQ (traceImpl demandEvent) ((controller query).run before.1.1)).run [])).run before.1.2

/-- Dropping only actual callback metadata restores the same full actual typed source outcome. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source) (log : List Block) :
    Prod.map id Prod.fst <$>
      (handler setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (before, log) =
      (runTyped query).run before := by
  simp only [handler, typed, StateT.run, Functor.map_map]
  have same := interpreted_trace_erases native ((controller query).run before.1) [] before.2
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) same
  simpa only [Functor.map_map, Prod.map_def, id_eq, StateT.run] using mapped

/-- Every appended block carries this actual callback tag, its actual source demand trace and its prestate-owned charge. -/
theorem query_block (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source × List Block)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (State n KemSK Platform source × List Block))
    (supported : result ∈ support ((handler setup checks wire source route sign input inside selected pairs publicKey challenge
      selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before)) :
    ∃ observed ∈ Traces demandEvent ((controller query).run before.1.1),
      result.1 = observed.1.1 ∧ result.2.1.1 = observed.1.2 ∧
      result.2.2 = before.2 ++ [⟨query, observed.2, cost query (core source before.1)⟩] := by
  simp only [handler, StateT.run, support_map] at supported
  obtain ⟨reached, possible, rfl⟩ := supported
  refine ⟨reached.1, ?_, rfl, rfl, rfl⟩
  apply OracleComp.support_simulateQ_run'_subset native _ before.1.2
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst possible
/-- Callback metadata erases from the complete adaptive execution with its original full poststate. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source) (log : List Block) :
    Prod.map id Prod.fst <$>
      (simulateQ (handler setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (before, log) =
      (simulateQ runTyped work).run before :=
  map_run_simulateQ_eq_of_query_map_eq
    (handler setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) runTyped Prod.fst
    (fun query state => query_erases setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query state.1 state.2) work (before, log)
/-- The actual callback's Server demand occurrences spend at most its own moved token's charge. -/
theorem query_atom_count (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source × List Block)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (State n KemSK Platform source × List Block))
    (supported : result ∈ support ((handler setup checks wire source route sign input inside selected pairs publicKey challenge
      selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before)) :
    (serverLog result.2.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) ≤
      (serverLog before.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) +
        cost query (core source before.1) := by
  obtain ⟨observed, member, _reply, _front, appended⟩ := query_block setup checks wire source route sign input inside selected pairs publicKey challenge
    selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before result supported
  rw [appended, serverLog_append, List.countP_append]
  apply Nat.add_le_add_left
  cases query with
  | inl coin => exact Nat.zero_le _
  | inr command => cases command with
    | build handle application =>
      have counted := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.trace_atom_count _ _
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.build_bound
          setup source sign view failure allocation erased helper writer reservePeer handle application before.1.1) observed member
      simpa only [serverEntries, cost, core] using counted
    | _ => exact Nat.zero_le _
/-- The actual callback's chronological Server atom demands are paid from its retained and future source credit. -/
theorem query_credit (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source × List Block)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (State n KemSK Platform source × List Block))
    (supported : result ∈ support ((handler setup checks wire source route sign input inside selected pairs publicKey challenge
      selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before)) :
    (serverLog result.2.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) +
        credit selectedAccept (core source result.2.1) ≤
      (serverLog before.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) +
        credit selectedAccept (core source before.1) := by
  have original : (result.1, result.2.1) ∈ support ((runTyped query).run before.1) := by
    rw [← query_erases setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before.1 before.2, support_map]
    exact Set.mem_image_of_mem (Prod.map id Prod.fst) supported
  have conserved := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.query_credit
    setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before.1 (result.1, result.2.1) original
  have counted := query_atom_count setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before result supported
  dsimp only at conserved
  omega
local notation "observedTyped" => handler setup checks wire source route sign input inside selected pairs publicKey challenge
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
/-- Every adaptive actual callback sequence retains the same chronological atom-demand credit. -/
theorem program_credit (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source × List Block) (result : A × (State n KemSK Platform source × List Block))
    (supported : result ∈ support ((simulateQ observedTyped work).run before)) :
    (serverLog result.2.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) +
        credit selectedAccept (core source result.2.1) ≤
      (serverLog before.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) +
        credit selectedAccept (core source before.1) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Nat.le_refl _
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact (ih middle.1 middle.2 continued).trans
      (query_credit setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before middle called)
/-- In a cold actual frontend, the full chronological Server demand log has at most one opaque-atom occurrence. -/
theorem initialized (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : State n KemSK Platform source)
    (sessions : before.1.1.server.sessions = []) (parsed : before.1.1.parsedAccepts = 0)
    (result : A × (State n KemSK Platform source × List Block))
    (supported : result ∈ support ((simulateQ observedTyped work).run (before, []))) :
    (serverLog result.2.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) ≤ 1 := by
  have conserved := program_credit setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work (before, []) result supported
  simp only [serverLog, List.map_nil, List.flatten_nil, List.countP_nil, core, credit, sessions, parsed,
    RegistrationNativeSecretWordAtomSessionCredit.count, RegistrationNativeSecretWordLifecycleCounter.available,
    Nat.zero_le, ite_true, Nat.zero_add] at conserved ⊢
  omega
/-- Two actual Server demand occurrences in this execution cannot both carry the selected opaque atom. -/
theorem not_both (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : State n KemSK Platform source)
    (sessions : before.1.1.server.sessions = []) (parsed : before.1.1.parsedAccepts = 0)
    (result : A × (State n KemSK Platform source × List Block))
    (supported : result ∈ support ((simulateQ observedTyped work).run (before, [])))
    (earlier middle later : List Message) (first second : Message)
    (shape : serverLog result.2.2 = earlier ++ [first] ++ middle ++ [second] ++ later) :
    ¬ (first.kem = RegistrationNativeSecretWord.Word.atom ∧ second.kem = RegistrationNativeSecretWord.Word.atom) := by
  have bounded := initialized setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work before sessions parsed result supported
  rintro ⟨one, two⟩
  simp only [shape, List.countP_append, List.countP_singleton, one, two, decide_true, ite_true] at bounded
  omega
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.Block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.Block

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.serverEntries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.serverEntries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.serverLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.serverLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_block

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_atom_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_atom_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.query_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.program_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.program_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.not_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.not_both
