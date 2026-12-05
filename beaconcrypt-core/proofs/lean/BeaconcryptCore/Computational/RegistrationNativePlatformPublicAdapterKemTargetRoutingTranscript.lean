-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep
/-! Transcript-level KEM-first routing on the real archival execution of `ArchivalIndexedSelection.program`. The first phase of the indexed archival template runs the adversary-side program `ArchivalRootKemSelection.firstProgram`, the actual ledger wrapper `RegistrationNativeLedger.wrap` lowered to Low callbacks, and returns the final ledger state, whose public transcript is the one the post phase sees. `builtFor` names a target `(a, c)` by the session with parsed ordinal `a` in that transcript and by KEM creation `c`.

`selection_routing` proves, for every key `key`, every selected ordinal `a` and every supported run of the program on `KemTargetRoutingStep.keyed key` (the real implementation counting the challenge-channel queries whose key is not `key`): the run's count is at most that of its first phase, and whenever the first phase's ledger transcript satisfies `builtFor … a c` for a key list whose entry `c` is `key`, the count is zero. Hence every challenge-channel encapsulation of the run uses exactly the key of the designated session's accept, the public key of KEM creation `c`; with `KemTargetRoutingComposition.program_challenges` (at most one challenge-channel query) and `KemTargetRouting.selection_first` (the early service substitutes exactly on that key), the KEM-first hybrid at `(a, c)` substitutes exactly the encapsulation of the session that `builtFor` designates.

The proof flattens the template's annotated first phase (`OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT`), composes it with the lowering into the native command implementation `KemTargetRoutingStep.native`, and runs the ledger wrapper jointly with it (`RegistrationNativeLedger.run_wrap`). An invariant over every admitted native-API query (`LedgerScope.as_mode`) says that the client's parsed-accept counter equals the number of parsed accepts in the native transcript, and that a positive count is witnessed by a parsed accept entry at parsed position `a` whose verified key is not `key` (`native_accept`, `native_other`; secrecy commands issue only coins and sends by `PqxdhDeploymentSecrecy.secrecy_frame`). At the end the designated session's accept is that unique entry (`accepted_of_parsed` and uniqueness of parsed positions), so a positive count contradicts `builtFor`. No cryptographic assumption is used; the only premise beyond configuration is the existing root-correctness premise `SourceRootCorrect`, plus a zero initial counter, which holds for the actual initial state (`RegistrationNativeParsedTargetActual.start_counter`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingTranscript
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca (MlKem768PublicKey)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingKey (Misrouted)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow (WindowAccept)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting (counted counted_bound)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped (scoped_invariant)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingStep (misrouted_challenged)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
open RegistrationNativeInterface (Entry)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "count" => RegistrationNativeEvents.parsedAcceptCount (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "parsed" => RegistrationNativeEvents.parsedAccept (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

private theorem count_cons (entry : Entry) (rest : List Entry) :
    count (entry :: rest) = (if parsed entry then 1 else 0) + count rest := by
  unfold RegistrationNativeEvents.parsedAcceptCount
  rw [List.filter_cons]
  split <;> simp [Nat.add_comm]

private theorem count_append (before : List Entry) (entry : Entry) :
    count (before ++ [entry]) = count before + (if parsed entry then 1 else 0) := by
  unfold RegistrationNativeEvents.parsedAcceptCount
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  split <;> simp

private theorem count_nil : count [] = 0 := rfl

private theorem parsed_unique (first : List Entry) : ∀ (second : List Entry) (left right : Entry) (after other : List Entry),
    first ++ left :: after = second ++ right :: other → parsed left = true → parsed right = true → count first = count second →
    left = right := by
  induction first with
  | nil =>
    intro second left right after other same leftParsed rightParsed counted
    cases second with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at same
      exact same.1
    | cons head second =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, -⟩ := same
      rw [count_cons, count_nil] at counted
      simp only [leftParsed, ite_true] at counted
      omega
  | cons head first ih =>
    intro second left right after other same leftParsed rightParsed counted
    cases second with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, -⟩ := same
      rw [count_cons, count_nil] at counted
      simp only [rightParsed, ite_true] at counted
      omega
    | cons head' second =>
      simp only [List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, rest⟩ := same
      rw [count_cons, count_cons] at counted
      exact ih second left right after other rest leftParsed rightParsed (by omega)

/-- A witness of a misrouted challenge: a parsed accept entry at parsed position `selectedAccept` whose verified PQ key is not `key`. -/
private def Bad (crypto : Pqxdh.Crypto) (selectedAccept : Nat) (key : MlKem768PublicKey) (transcript : List Entry) : Prop :=
  ∃ (first : List Entry) (raw : Pqxdh.Bytes) (reply : Option Nat) (after : List Entry),
    transcript = first ++ Entry.mk (.inl (.inr (.accept raw))) reply :: after ∧ count first = selectedAccept ∧
    (RegistrationNativeWire.readInit canonical raw).isSome = true ∧
    RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey crypto (RegistrationNativeWire.ledgerCodec wire) raw ≠ some key

private theorem bad_append (crypto : Pqxdh.Crypto) (selectedAccept : Nat) (key : MlKem768PublicKey) (transcript : List Entry)
    (bad : Bad crypto selectedAccept key transcript) (entry : Entry) : Bad crypto selectedAccept key (transcript ++ [entry]) := by
  obtain ⟨first, raw, reply, after, split, counted, decoded, wrong⟩ := bad
  exact ⟨first, raw, reply, after ++ [entry], by rw [split]; simp, counted, decoded, wrong⟩

private theorem routed_session (crypto : Pqxdh.Crypto) (selectedAccept : Nat) (key : MlKem768PublicKey) (transcript : List Entry)
    (session : Nat)
    (ordinal : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical (transcript.map Entry.erase) session =
      some selectedAccept)
    (encapsulated : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto (RegistrationNativeWire.ledgerCodec canonical)
      (transcript.map Entry.erase) session = some key)
    (bad : Bad crypto selectedAccept key transcript) : False := by
  rw [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey_accept, Option.bind_eq_some_iff] at encapsulated
  obtain ⟨raw, accepted, keyFound⟩ := encapsulated
  have candidateFound := keyFound
  unfold RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey at candidateFound
  cases candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw with
  | none => simp [candidate] at candidateFound
  | some found =>
    obtain ⟨packet, decoded⟩ := RegistrationNativeParsedTarget.candidate_parsed canonical raw found candidate
    obtain ⟨first, raw', packet', after, split, counted, _, accepted'⟩ :=
      RegistrationNativePlatformPublicAdapterKemTargetRouting.accepted_of_parsed canonical transcript session selectedAccept raw packet
        ordinal accepted decoded
    have sameRaw : raw' = raw := Option.some.inj (accepted'.symm.trans accepted)
    subst sameRaw
    obtain ⟨first2, raw2, reply2, after2, split2, counted2, decoded2, wrong⟩ := bad
    have unique := parsed_unique first first2 _ _ after after2 (split.symm.trans split2)
      (by simp [RegistrationNativeEvents.parsedAccept, decoded]) (by simpa [RegistrationNativeEvents.parsedAccept] using decoded2)
      (counted.trans counted2.symm)
    simp only [Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, RegistrationNativeInterface.Command.accept.injEq] at unique
    obtain ⟨rfl, -⟩ := unique
    exact wrong keyFound

private theorem post_window (selectedAccept : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post (n := n) (source := source)) work).IsQueryBoundP
      (WindowAccept (n := n) (source := source) selectedAccept) 0 :=
  RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false _ _) (fun query => by
    simp [RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post, isQueryBoundP_query_iff, WindowAccept])

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "keyedAt" key:max => RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.keyed (n := n) (source := source) (E := E) (P := P)
  setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key

local notation "nativeAt" key:max selectedAccept:max archived:max => RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native (n := n)
  (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation reserveRegistration
  reservePeer reserveFrame erased helper writer key selectedAccept archived

local notation "jointAt" key:max selectedAccept:max archived:max serverKid:max bounds:max => RegistrationNativeLedger.interpreted
  (nativeAt key selectedAccept archived) setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) serverKid bounds

local notation "compiled" => RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E)
  (KemSK := KemSK) setup checks

local notation "JointState" => RegistrationNativeLedger.State × (Archive × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))

/-- The joint invariant of the ledger transcript and the instrumented real state. -/
private def Holds (crypto : Pqxdh.Crypto) (selectedAccept : Nat) (key : MlKem768PublicKey) (state : JointState) : Prop :=
  state.2.2.1.1.1.1.parsedAccepts = count state.1.transcript ∧ (0 < state.2.2.2 → Bad crypto selectedAccept key state.1.transcript)

private theorem core_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (key : MlKem768PublicKey)
    (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativeInterface.Spec.Domain) (allowed : RegistrationNativePlatformPublicAdapterLedgerScope.Allowed query)
    (before : JointState) (holds : Holds setup.source.crypto selectedAccept key before) (result)
    (reached : result ∈ support (((jointAt key selectedAccept archived serverKid bounds) (.inl query)).run before)) :
    Holds setup.source.crypto selectedAccept key result.2 := by
  rcases before with ⟨ledger, state⟩
  obtain ⟨counterEq, badOld⟩ := holds
  change state.2.1.1.1.1.parsedAccepts = count ledger.transcript at counterEq
  change 0 < state.2.2 → Bad setup.source.crypto selectedAccept key ledger.transcript at badOld
  simp only [RegistrationNativeLedger.interpreted, QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map, Set.mem_image] at reached
  obtain ⟨middle, middleReached, rfl⟩ := reached
  rw [RegistrationNativeLedger.query_forward, simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at middleReached
  obtain ⟨inner, innerReached, rfl⟩ := middleReached
  change inner.2.2.1.1.1.1.parsedAccepts = count (ledger.transcript ++ [⟨.inl query, inner.1⟩]) ∧
    (0 < inner.2.2.2 → Bad setup.source.crypto selectedAccept key (ledger.transcript ++ [⟨.inl query, inner.1⟩]))
  rw [count_append]
  by_cases accept : ∃ raw, query = .inr (.accept raw)
  · obtain ⟨raw, rfl⟩ := accept
    have step := RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_accept setup checks route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct key selectedAccept archived raw allowed
      state inner innerReached
    have parsedEq : parsed ⟨.inl (.inr (.accept raw)), inner.1⟩ = (RegistrationNativeWire.readInit wire raw).isSome := rfl
    rw [parsedEq]
    refine ⟨by rw [step.1, counterEq], fun positive => ?_⟩
    by_cases grew : state.2.2 < inner.2.2.2
    · obtain ⟨selected, other, found, different⟩ := step.2 grew
      have decoded : (RegistrationNativeWire.readInit canonical raw).isSome = true := by
        have candidateFound := found
        unfold RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey at candidateFound
        cases candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire) raw with
        | none => simp [candidate] at candidateFound
        | some accepted =>
          obtain ⟨packet, packetFound⟩ := RegistrationNativeParsedTarget.candidate_parsed wire raw accepted candidate
          change (RegistrationNativeWire.readInit wire raw).isSome = true
          rw [packetFound]
          rfl
      refine ⟨ledger.transcript, raw, inner.1, [], rfl, by rw [← counterEq]; exact selected, decoded, ?_⟩
      rw [found]
      exact fun same => different (Option.some.inj same)
    · exact bad_append _ _ _ _ (badOld (by omega)) _
  · have step := RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_other setup checks route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct key selectedAccept archived query
      (fun raw same => accept ⟨raw, same⟩) state inner innerReached
    have parsedEq : parsed ⟨.inl query, inner.1⟩ = false := by
      rcases query with coin | command
      · rfl
      · cases command with
        | accept raw => exact absurd ⟨raw, rfl⟩ accept
        | _ => rfl
    rw [parsedEq]
    refine ⟨by rw [step.1, counterEq]; simp, fun positive => bad_append _ _ _ _ (badOld (by omega)) _⟩

private theorem secrecy_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (key : MlKem768PublicKey)
    (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (secrecy : PqxdhDeploymentInterface.Secrecy) (before : JointState) (holds : Holds setup.source.crypto selectedAccept key before) (result)
    (reached : result ∈ support (((jointAt key selectedAccept archived serverKid bounds) (.inr secrecy)).run before)) :
    Holds setup.source.crypto selectedAccept key result.2 := by
  rcases before with ⟨ledger, state⟩
  obtain ⟨counterEq, badOld⟩ := holds
  change state.2.1.1.1.1.parsedAccepts = count ledger.transcript at counterEq
  change 0 < state.2.2 → Bad setup.source.crypto selectedAccept key ledger.transcript at badOld
  simp only [RegistrationNativeLedger.interpreted, QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map, Set.mem_image] at reached
  obtain ⟨middle, middleReached, rfl⟩ := reached
  rw [RegistrationNativeLedger.query_secrecy, simulateQ_map, ← QueryImpl.simulateQ_compose, StateT.run_map, support_map] at middleReached
  obtain ⟨inner, innerReached, rfl⟩ := middleReached
  have frame := PqxdhDeploymentSecrecy.secrecy_frame setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) serverKid bounds
    secrecy ledger.ledger
  have scope := (isQueryBoundP_zero_iff _ (fun legacy => PqxdhDeploymentSecrecy.coinOrSend legacy = true)).mp
    (IsQueryBoundP.of_imp (fun legacy hit => by simpa using hit) frame)
  have quiet := scoped_invariant _ _ (fun current : Archive × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat) =>
      current.2.1.1.1.1.parsedAccepts = state.2.1.1.1.1.parsedAccepts ∧ current.2.2 ≤ state.2.2) ?_ _ scope state ⟨rfl, le_refl _⟩
    inner innerReached
  · change inner.2.2.1.1.1.1.parsedAccepts = count (ledger.transcript ++ [⟨.inr secrecy, inner.1.1⟩]) ∧
      (0 < inner.2.2.2 → Bad setup.source.crypto selectedAccept key (ledger.transcript ++ [⟨.inr secrecy, inner.1.1⟩]))
    rw [count_append]
    have parsedEq : parsed ⟨.inr secrecy, inner.1.1⟩ = false := rfl
    rw [parsedEq]
    refine ⟨by rw [quiet.1, counterEq]; simp, fun positive => bad_append _ _ _ _ (badOld (by omega)) _⟩
  · intro legacy coin current hold outcome outcomeReached
    rw [QueryImpl.apply_compose] at outcomeReached
    have quietStep : outcome.2.2.1.1.1.1.parsedAccepts = current.2.1.1.1.1.parsedAccepts ∧ outcome.2.2.2 ≤ current.2.2 := by
      rcases legacy with flip | command
      · simp only [RegistrationNativeLedger.legacyLift, simulateQ_spec_query] at outcomeReached
        exact RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_other setup checks route representation created credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct key selectedAccept archived (.inl flip)
          (fun raw same => by cases same) current outcome outcomeReached
      · cases command with
        | serverSend keyId plaintext =>
          simp only [RegistrationNativeLedger.legacyLift, simulateQ_spec_query] at outcomeReached
          exact RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_other setup checks route representation created credential
            view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct key selectedAccept archived (.inr (.serverSend keyId plaintext))
            (fun raw same => by cases same) current outcome outcomeReached
        | beaconSend owner plaintext =>
          simp only [RegistrationNativeLedger.legacyLift, simulateQ_spec_query] at outcomeReached
          exact RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_other setup checks route representation created credential
            view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct key selectedAccept archived (.inr (.beaconSend owner plaintext))
            (fun raw same => by cases same) current outcome outcomeReached
        | _ => simp [PqxdhDeploymentSecrecy.coinOrSend] at coin
    exact ⟨quietStep.1.trans hold.1, quietStep.2.trans hold.2⟩

private theorem first_phase (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (past : Archive) (initial : RegistrationNativeExperiment.Initial n KemSK source) (key : MlKem768PublicKey) (selectedAccept : Nat)
    (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) (zero : before.1.1.1.parsedAccepts = 0) (phase)
    (reached : phase ∈ support ((simulateQ (keyedAt key ∘ₛ compiled selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) initial.created) (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)).run past)).run (before, 0)))
    (session : Nat)
    (ordinal : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical phase.1.1.2.ledger.transcript session =
      some selectedAccept)
    (encapsulated : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) phase.1.1.2.ledger.transcript session = some key) :
    phase.2.2 = 0 := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, support_map] at reached
  obtain ⟨joint, jointReached, rfl⟩ := reached
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram,
    RegistrationNativePlatformPublicAdapterLedgerCompile.program] at jointReached
  rw [← QueryImpl.simulateQ_compose] at jointReached
  have nativeReached : joint ∈ support ((simulateQ (nativeAt key selectedAccept initial.created)
      (RegistrationNativeLedger.wrap setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) initial.public.serverKeyId bounds
        (RegistrationNativeInterface.asModeO mode (RegistrationNativePlatformPublicAdapterInterface.compile mode (first initial.public))))).run
      (past, (before, 0))) := jointReached
  have wrapped := RegistrationNativeLedger.run_wrap (nativeAt key selectedAccept initial.created) setup.source.crypto
    (RegistrationNativeWire.ledgerCodec canonical) initial.public.serverKeyId bounds
    (RegistrationNativeInterface.asModeO mode (RegistrationNativePlatformPublicAdapterInterface.compile mode (first initial.public)))
    (past, (before, 0))
  have interpretedReached : (joint.1.1, (joint.1.2, joint.2)) ∈ support ((simulateQ
      (jointAt key selectedAccept initial.created initial.public.serverKeyId bounds)
      (RegistrationNativeInterface.asModeO mode (RegistrationNativePlatformPublicAdapterInterface.compile mode (first initial.public)))).run
      (RegistrationNativeLedger.empty, (past, (before, 0)))) := by
    rw [wrapped, support_map]
    exact ⟨joint, nativeReached, rfl⟩
  have initialHolds : Holds setup.source.crypto selectedAccept key (RegistrationNativeLedger.empty, (past, (before, 0))) := by
    refine ⟨?_, fun impossible => absurd impossible (Nat.lt_irrefl 0)⟩
    change before.1.1.1.parsedAccepts = count []
    rw [zero, count_nil]
  have final := scoped_invariant _ RegistrationNativePlatformPublicAdapterLedgerScope.FullAllowed
    (Holds setup.source.crypto selectedAccept key) (fun query allowed current hold outcome outcomeReached => by
      rcases query with core | secrecy
      · exact core_step setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased
          helper writer correct key selectedAccept initial.created initial.public.serverKeyId bounds core allowed current hold outcome
          outcomeReached
      · exact secrecy_step setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased
          helper writer correct key selectedAccept initial.created initial.public.serverKeyId bounds secrecy current hold outcome
          outcomeReached) _
    (RegistrationNativePlatformPublicAdapterLedgerScope.as_mode mode (first initial.public)) _ initialHolds _ interpretedReached
  have consistent := RegistrationNativeLedger.wrap_consistent setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical)
    initial.public.serverKeyId bounds _ joint.1 (support_simulateQ_run'_subset (nativeAt key selectedAccept initial.created)
      (RegistrationNativeLedger.wrap setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) initial.public.serverKeyId bounds
        (RegistrationNativeInterface.asModeO mode (RegistrationNativePlatformPublicAdapterInterface.compile mode (first initial.public))))
      (past, (before, 0)) (by
      rw [StateT.run'_eq, support_map]
      exact ⟨joint, nativeReached, rfl⟩))
  change RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical joint.1.2.ledger.transcript session =
    some selectedAccept at ordinal
  change RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey setup.source.crypto
    (RegistrationNativeWire.ledgerCodec canonical) joint.1.2.ledger.transcript session = some key at encapsulated
  rw [consistent] at ordinal encapsulated
  change joint.2.2.2 = 0
  by_contra positive
  exact routed_session setup.source.crypto selectedAccept key _ session ordinal encapsulated (final.2 (Nat.pos_of_ne_zero positive))

/-- Transcript-level KEM-first routing on the real archival KEM-first execution of `ArchivalIndexedSelection.program`. Run the program on `KemTargetRoutingStep.keyed key`, the real implementation `ArchivalIndexedReal.implementation` (actual archival service and extractor) with a counter of the challenge-channel queries whose key is not `key`, from a state whose parsed-accept counter is zero. Every supported run decomposes into a supported run of its first phase (the annotated `firstProgram`, whose output carries the final ledger state seen by the post phase) whose count bounds the whole count, and if that ledger transcript satisfies `builtFor … selectedAccept c` for a key list whose entry `c` is `key`, then no challenge-channel query of the run carries a key other than `key`: the routed encapsulation is exactly the designated session's, to the public key of KEM creation `c`. -/
theorem selection_routing (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (past : Archive) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (key : MlKem768PublicKey) (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK)
    (zero : before.1.1.1.parsedAccepts = 0) (result : Bool × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (keyedAt key)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after budget past initial
        selectedAccept)).run (before, 0))) :
    ∃ phase ∈ support ((simulateQ (keyedAt key) (simulateQ (compiled selectedAccept.val)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) initial.created) (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)).run past))).run (before, 0)),
      result.2.2 ≤ phase.2.2 ∧ ∀ (keys : List MlKem768PublicKey) (c : Nat),
        RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor setup.source.crypto canonical phase.1.1.2.ledger.transcript keys
          selectedAccept.val c → keys[c]? = some key → result.2.2 = 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.template
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program at supported
  rw [← QueryImpl.simulateQ_compose, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨phase, reached, rest⟩ := supported
  have tail : result.2.2 ≤ phase.2.2 := by
    rw [QueryImpl.simulateQ_compose] at rest
    refine (counted_bound _ _ _ 0 ?_ phase.2 result rest).trans (le_of_eq (Nat.add_zero _))
    refine IsQueryBoundP.of_imp (fun routed hit => misrouted_challenged _ routed hit) ?_
    refine RawCtxSourceOpen.simulate_bound _ (WindowAccept (n := n) (source := source) selectedAccept.val) _ _ 0 ?_
      (RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges (n := n) (source := source) (E := E) (KemSK := KemSK)
        setup checks selectedAccept.val)
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (fun impossible => impossible), fun terminal => by
      simpa [WindowAccept] using post_window (n := n) (source := source) selectedAccept.val _⟩
  refine ⟨phase, by rw [QueryImpl.simulateQ_compose] at reached; exact reached, tail, fun keys c built row => ?_⟩
  obtain ⟨session, found, ordinal, encapsulated, keyAt⟩ := built
  have same : found = key := Option.some.inj (keyAt.symm.trans row)
  subst same
  have zeroCount := first_phase setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased
    helper writer correct bounds mode first past initial found selectedAccept.val before zero phase reached session
    ordinal encapsulated
  omega

example (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (past : Archive) (selectedAccept : Fin budget.accept) (key : MlKem768PublicKey)
    (previous : P) (book : Book) (result : Bool × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (keyedAt key)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after budget past initial
        selectedAccept)).run ((((RegistrationNativeKemServerState.project initial.state, previous), book), PqxdhLiveKemBirth.empty), 0))) :
    ∃ phase ∈ support ((simulateQ (keyedAt key) (simulateQ (compiled selectedAccept.val)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) initial.created) (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)).run past))).run
          ((((RegistrationNativeKemServerState.project initial.state, previous), book), PqxdhLiveKemBirth.empty), 0)),
      result.2.2 ≤ phase.2.2 ∧ ∀ (keys : List MlKem768PublicKey) (c : Nat),
        RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor setup.source.crypto canonical phase.1.1.2.ledger.transcript keys
          selectedAccept.val c → keys[c]? = some key → result.2.2 = 0 :=
  selection_routing setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased
    helper writer correct bounds mode first after budget past initial selectedAccept key _
    (RegistrationNativeParsedTargetActual.start_counter setup source ensureInit identityIndex serverKeyId initial started) result supported

local notation "real" => RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation (n := n) (source := source) (E := E) (P := P)
  setup (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation created
    credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
  (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

example (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (past : Archive) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (key : MlKem768PublicKey) (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    Prod.map id Prod.fst <$> (simulateQ (keyedAt key)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after budget past initial
          selectedAccept)).run (before, 0) =
      (simulateQ real (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after
        budget past initial selectedAccept)).run before ∧
    ∀ result ∈ support ((simulateQ (counted (RegistrationNativePlatformPublicAdapterKemTargetRouting.Challenged
        (ambient := RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient (n := n) (source := source) (E := E))
        (KemSK := KemSK)) real)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after budget past initial
        selectedAccept)).run (before, 0)), result.2.2 ≤ 1 :=
  ⟨RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_project _ _ _ _,
    fun result supported => RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition.program_challenges setup checks route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct
      bounds mode first after budget past initial selectedAccept before result supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingTranscript

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingTranscript.selection_routing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingTranscript.selection_routing
