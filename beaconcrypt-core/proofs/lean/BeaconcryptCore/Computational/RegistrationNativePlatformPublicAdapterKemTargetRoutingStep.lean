-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile
/-! Per-native-command step facts of the KEM-first routing on the real archival execution, for the key-indexed instrumentation `keyed key`: the real implementation with a counter of the challenge-channel queries whose key is not `key` (`KemTargetRoutingKey.Misrouted (some key)`).

`native key selectedAccept archived` is the archival KEM-first execution of one native ledger command, seen from the native API: the command is lowered to its Low callback (`LedgerCompile.lower`), the template reads the client, runs the callback annotated with the read parsed-accept counter (`ArchivalIndexedTemplate.annotated`), and reads the client again, and every compiled template query (`ArchivalIndexedEarly.compile`) runs on `keyed key`. `native_accept` proves for a representable native accept that the parsed-accept counter grows by one exactly when the accept bytes parse, and that the misrouted count can grow only when the pre-call counter is the selected ordinal and the accept bytes carry a verified PQ key different from `key`. `native_other` proves that every other native command leaves the counter unchanged and does not grow the misrouted count. The generic lemmas `KemTargetRoutingScoped.scoped_invariant` and `counted_mono` lift per-query facts. The ingredients are the exact typed counter law `KemTargetRoutingCoupling.typed_real`, the per-callback window `KemTargetRoutingWindow.compile_challenges` and the key statement `KemTargetRoutingKey.template_key`, transferred to the key-indexed counter by a monotonicity lemma of the counting instrumentation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca (MlKem768PublicKey)
open RegistrationNativePlatformPublicAdapterKemTargetRouting (Challenged)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingKey (expected Misrouted)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow (WindowAccept LowAccept)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting (counted counted_support counted_bound)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped (scoped_invariant counted_mono)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Routed" => RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient (n := n) (source := source) (E := E)
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "Template" => RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)
local notation "wire" => RegistrationNativeConcreteCodec.wire

private noncomputable def parsedLow : (Low).Domain → Nat
  | .inl (.inr (.accept raw)) => if (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw)).isSome then 1 else 0
  | _ => 0

private theorem kind_accept (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (hit : RegistrationNativeSecretWordTargetCounter.isAccept query = true) : RegistrationNativeRawAdapter.kind query = 3 := by
  rcases query with coin | command
  · simp [RegistrationNativeSecretWordTargetCounter.isAccept] at hit
  · cases command <;> simp_all [RegistrationNativeSecretWordTargetCounter.isAccept, RegistrationNativeRawAdapter.kind]

private theorem low_accepts (query : (Low).Domain) :
    (simulateQ (RegistrationNativeRawAdapter.adapter wire) (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)).IsQueryBoundP
      (fun typed => RegistrationNativeRawAdapter.kind typed = 3) (if LowAccept query then 1 else 0) := by
  rcases query with query | query
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      simulateQ_spec_query, LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] using RegistrationNativeRawAdapter.query_bound wire _ 3
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query, LowAccept,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery] using RegistrationNativeRawAdapter.query_bound wire _ 3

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

local notation "service" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks
  wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

local notation "real" => RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation (n := n) (source := source) (E := E) (P := P)
  setup service (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

local notation "compiled" => RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E)
  (KemSK := KemSK) setup checks

local notation "typedHandler" => RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire

/-- The real archival implementation with a counter of the challenge-channel queries whose key is not `key`. -/
noncomputable def keyed (key : MlKem768PublicKey) :=
  counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) (some key)) real

private theorem get_keyed (key : MlKem768PublicKey) (selectedAccept : Nat)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat) :
    (simulateQ (keyed (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer key) (compiled selectedAccept (.inr (.inl ())))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1.1,
        ((((RegistrationNativeKemServerState.mask before.1.1.1.1, before.1.1.1.2), before.1.1.2), before.1.2), before.2)) := by
  rcases before with ⟨⟨⟨⟨client, previous⟩, book⟩, pool⟩, count⟩
  simp [keyed, RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root,
    RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed, QueryImpl.compose,
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.actual,
    RegistrationNativePlatformPublicAdapterArchivalRootClient.get, RegistrationNativeKemServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile,
    RegistrationNativeKemRouting.route, counted, RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation,
    RegistrationNativePlatformPublicAdapterArchivalIndexedReal.other, RegistrationNativeKemInterface.source,
    RegistrationNativeKemRouting.publicAmbient, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService, RegistrationNativeKemServerInterface.other,
    StateT.run, Misrouted]

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService

/-- The template callback of one Low query on `keyed key`: the two Native reads around the annotated callback, every compiled template query run on `keyed key`, with the archive and the instrumented real state as one product state. -/
noncomputable def callback (key : MlKem768PublicKey) (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) :=
  ((keyed (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer key ∘ₛ compiled selectedAccept).mapStateTBase
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) archived)).flattenStateT

/-- The archival KEM-first execution of one native ledger command on `keyed key`: lowering, the annotated template callback with its two Native reads, and the indexed compiler at `selectedAccept`. -/
noncomputable def native (key : MlKem768PublicKey) (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) :=
  callback (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer key selectedAccept archived ∘ₛ RegistrationNativePlatformPublicAdapterLedgerCompile.lower

private theorem other_counter (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (exposed : Bool) (query : (Low).Domain)
    (other : ¬ LowAccept query) (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK)
    (masked : RegistrationNativeKemServerState.mask before.1.1.1 = before.1.1.1) (result)
    (supported : result ∈ support ((simulateQ real (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n)
      (source := source) (E := E) (KemSK := KemSK) exposed)
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootTyped.free at supported
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at supported
  have bounded := low_accepts query
  simp only [other, ite_false] at bounded
  have scope : (simulateQ (RegistrationNativeRawAdapter.adapter wire) (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)).AllQueriesSatisfy
      (fun typed => RegistrationNativeSecretWordTargetCounter.isAccept typed = false) := by
    refine (isQueryBoundP_zero_iff _ _).mp (IsQueryBoundP.of_imp (fun typed hit => kind_accept typed ?_) bounded)
    simpa using hit
  refine (scoped_invariant _ _ (fun state => RegistrationNativeKemServerState.mask state.1.1.1 = state.1.1.1 ∧
    state.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts) ?_ _ scope before ⟨masked, rfl⟩ result supported).2
  intro typed quiet current holds outcome reached
  rcases current with ⟨⟨⟨client, previous⟩, book⟩, pool⟩
  rw [QueryImpl.apply_compose, QueryImpl.simulateQ_compose] at reached
  obtain ⟨final, counter, same⟩ := RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.typed_real setup checks route representation
    created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct exposed typed client
    previous book pool holds.1 outcome reached
  rw [quiet] at counter
  change outcome.2.1.1.1 = RegistrationNativeKemServerState.project final at same
  rw [same]
  refine ⟨rfl, ?_⟩
  change final.parsedAccepts = before.1.1.1.parsedAccepts
  rw [counter]
  simpa using holds.2

private theorem low_counter (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (exposed : Bool) (query : (Low).Domain)
    (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK)
    (masked : RegistrationNativeKemServerState.mask before.1.1.1 = before.1.1.1) (result)
    (supported : result ∈ support ((simulateQ real (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n)
      (source := source) (E := E) (KemSK := KemSK) exposed)
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + parsedLow query := by
  by_cases accept : ∃ raw, query = .inl (.inr (.accept raw))
  · obtain ⟨raw, rfl⟩ := accept
    rcases before with ⟨⟨⟨client, previous⟩, book⟩, pool⟩
    cases parsed : RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw) with
    | none =>
      have shape : RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks
          (.inl (.inr (.accept raw))) = pure none := by
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
          RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
          simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, parsed, simulateQ_pure]
      rw [shape] at supported
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      simp [parsedLow, parsed]
    | some packet =>
      have shape : RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks
          (.inl (.inr (.accept raw))) = RegistrationNativeRawAdapter.resultOption <$> typedHandler (.inr (.accept packet)) := by
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
          RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
          simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, parsed, simulateQ_map]
      rw [shape, simulateQ_map, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨inner, reached, rfl⟩ := supported
      obtain ⟨final, counter, same⟩ := RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.typed_real setup checks route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct
        exposed (.inr (.accept packet)) client previous book pool masked inner reached
      change inner.2.1.1.1 = RegistrationNativeKemServerState.project final at same
      change inner.2.1.1.1.parsedAccepts = client.parsedAccepts + parsedLow (.inl (.inr (.accept raw)))
      rw [same]
      change final.parsedAccepts = _
      simp [counter, parsedLow, parsed, RegistrationNativeSecretWordTargetCounter.isAccept]
  · have zero : parsedLow query = 0 := by
      rcases query with (coin | command) | refused
      · rfl
      · cases command with
        | accept raw => exact absurd ⟨raw, rfl⟩ accept
        | _ => rfl
      · rfl
    have other : ¬ LowAccept query := by
      rcases query with (coin | command) | refused
      · simp [LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore, PqxdhDeploymentCompileBudget.commandKind]
      · cases command with
        | accept raw => exact absurd ⟨raw, rfl⟩ accept
        | _ => simp [LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
            RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedgerCaps.coreKind,
            RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentCompileBudget.commandKind]
      · cases refused <;> simp [LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativeLedgerCaps.coreKind,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentCompileBudget.commandKind]
    rw [zero, Nat.add_zero]
    exact other_counter setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer correct exposed query other before masked result supported

omit primitive in
private theorem low_compiled (selectedAccept ordinal : Nat) (query : (Low).Domain) :
    compiled selectedAccept (.inl (ordinal, query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK)
        (decide (ordinal = selectedAccept)))
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed,
    RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.actual]

omit primitive in
/-- A challenge-channel query with a key other than the expected one is a challenge-channel query. -/
theorem misrouted_challenged (key : Option MlKem768PublicKey)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (hit : Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key query) : Challenged (ambient := Routed) (KemSK := KemSK) query := by
  rcases query with query | (query | requested)
  · exact hit
  · exact hit
  · trivial

omit primitive in
private theorem annotated_run (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (query : (Low).Domain) (past : Archive) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) archived query).run past = (do
      let before ← (Template).query (.inr (.inl ()))
      let reply ← (Template).query (.inl (before.parsedAccepts, query))
      let after ← (Template).query (.inr (.inl ()))
      pure (reply, past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields archived before ++
        (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields archived after ++
          RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after))) := rfl

private theorem block (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (key : MlKem768PublicKey) (selectedAccept : Nat)
    (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (query : (Low).Domain) (past : Archive)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : ((Low).Range query × Archive) × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (keyed (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer key ∘ₛ compiled selectedAccept)
      ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) archived query).run past)).run before)) :
    result.2.1.1.1.1.parsedAccepts = before.1.1.1.1.parsedAccepts + parsedLow query ∧
      (before.2 < result.2.2 → before.1.1.1.1.parsedAccepts = selectedAccept ∧
        ∃ other, expected setup.source.crypto query = some other ∧ other ≠ key) := by
  rcases before with ⟨⟨⟨⟨client, previous⟩, book⟩, pool⟩, count⟩
  rw [annotated_run] at supported
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, QueryImpl.apply_compose, StateT.run_bind,
    get_keyed setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer, pure_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at supported
  obtain ⟨middle, reached, rfl⟩ := supported
  refine ⟨?_, fun grew => ?_⟩
  · have projected := counted_support _ _ _ _ middle reached
    rw [low_compiled] at projected
    exact low_counter setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer correct _ query _ rfl _ projected
  · have window := counted_bound _ _ _ _ (IsQueryBoundP.of_imp (fun routed hit => misrouted_challenged _ routed hit)
      (RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges (n := n) (source := source) (E := E) (KemSK := KemSK)
        setup checks selectedAccept (.inl ((RegistrationNativeKemServerState.mask client).parsedAccepts, query)))) _ middle reached
    have selected : client.parsedAccepts = selectedAccept := by
      by_contra other
      have : ¬ WindowAccept (n := n) (source := source) selectedAccept (.inl ((RegistrationNativeKemServerState.mask client).parsedAccepts, query)) :=
        fun hit => other hit.1
      simp only [this, ite_false, Nat.add_zero] at window
      change count < middle.2.2 at grew
      omega
    refine ⟨selected, ?_⟩
    by_contra wrong
    have imp : ∀ routed, Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) (some key) routed →
        Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) (expected setup.source.crypto query) routed := by
      intro routed hit
      rcases routed with routed | (routed | requested)
      · exact hit
      · exact hit
      · change expected setup.source.crypto query ≠ some requested
        change some key ≠ some requested at hit
        intro same
        exact wrong ⟨requested, same, fun equal => hit (by rw [equal])⟩
    obtain ⟨total, moved, bound⟩ := counted_mono _ _ imp real _ _ count count middle reached
    have quiet := RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.template_key setup checks route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept
      ((Template).query (.inl ((RegistrationNativeKemServerState.mask client).parsedAccepts, query)) : OracleComp (Template) _) _
      (middle.1, (middle.2.1, total))
      (by rw [simulateQ_spec_query]; exact moved)
    change count < middle.2.2 at grew
    change total ≤ count at quiet
    omega

private theorem quiet_query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (key : MlKem768PublicKey)
    (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) {query : (Low).Domain}
    (before : Archive × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)) {result}
    (supported : result ∈ support ((simulateQ (callback (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer key selectedAccept archived) ((Low).query query)).run before))
    (zero : parsedLow query = 0) (none : expected setup.source.crypto query = none) :
    result.2.2.1.1.1.1.parsedAccepts = before.2.1.1.1.1.parsedAccepts ∧ result.2.2.2 ≤ before.2.2 := by
  rcases before with ⟨past, state⟩
  rw [simulateQ_spec_query] at supported
  unfold callback at supported
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  have step := block setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer correct key selectedAccept archived query past state inner reached
  rw [zero, Nat.add_zero] at step
  refine ⟨step.1, Nat.le_of_not_lt fun grew => ?_⟩
  obtain ⟨other, found, _⟩ := (step.2 grew).2
  rw [none] at found
  cases found

private theorem quiet_pure {Result : Type} (key : MlKem768PublicKey) (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    {value : Result} (before : Archive × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)) {result}
    (supported : result ∈ support ((simulateQ (callback (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer key selectedAccept archived) (pure value)).run before)) :
    result.2.2.1.1.1.1.parsedAccepts = before.2.1.1.1.1.parsedAccepts ∧ result.2.2.2 ≤ before.2.2 := by
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst supported
  exact ⟨rfl, le_refl _⟩

/-- A representable native accept on the KEM-first execution: the parsed-accept counter grows by one exactly when the accept bytes parse, and the count of challenge-channel queries with a key other than `key` grows only if the pre-call counter is the selected ordinal and the accept bytes carry a verified PQ key other than `key`. -/
theorem native_accept (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (key : MlKem768PublicKey)
    (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max)
    (before : Archive × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)) (result)
    (supported : result ∈ support ((native (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation reserveRegistration
      reservePeer reserveFrame erased helper writer key selectedAccept archived (.inr (.accept raw))).run before)) :
    result.2.2.1.1.1.1.parsedAccepts = before.2.1.1.1.1.parsedAccepts + (if (RegistrationNativeWire.readInit wire raw).isSome then 1 else 0) ∧
      (before.2.2 < result.2.2.2 → before.2.1.1.1.1.parsedAccepts = selectedAccept ∧
        ∃ other, RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey setup.source.crypto
          (RegistrationNativeWire.ledgerCodec wire) raw = some other ∧ other ≠ key) := by
  rcases before with ⟨past, state⟩
  unfold native at supported
  rw [QueryImpl.apply_compose] at supported
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at supported
  unfold callback at supported
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  have step := block setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer correct key selectedAccept archived _ past state inner reached
  simp only [parsedLow, expected, RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes] at step
  exact step

/-- Every native command other than an accept leaves the parsed-accept counter unchanged and never grows the count of challenge-channel queries with a key other than `key`. -/
theorem native_other (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (key : MlKem768PublicKey)
    (selectedAccept : Nat) (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (query : RegistrationNativeInterface.Spec.Domain)
    (other : ∀ raw, query ≠ .inr (.accept raw))
    (before : Archive × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)) (result)
    (supported : result ∈ support ((native (n := n) (source := source) (E := E) (P := P) setup checks route representation created credential view failure allocation reserveRegistration
      reservePeer reserveFrame erased helper writer key selectedAccept archived query).run before)) :
    result.2.2.1.1.1.1.parsedAccepts = before.2.1.1.1.1.parsedAccepts ∧ result.2.2.2 ≤ before.2.2 := by
  unfold native at supported
  rw [QueryImpl.apply_compose] at supported
  rcases query with coin | command
  · simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
    exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
  · cases command with
    | accept raw => exact absurd rfl (other raw)
    | create ed ml kid =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
      split_ifs at supported
      · exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
      · exact quiet_pure setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer key selectedAccept archived before supported
      · exact quiet_pure setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer key selectedAccept archived before supported
    | build handle payload =>
      cases payload with
      | none =>
        simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
        exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
      | some bytes =>
        simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
        split_ifs at supported
        · exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
        · exact quiet_pure setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer key selectedAccept archived before supported
    | bundle _ | hmac _ _ | hash _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
      exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
    | finish _ _ | serverRaw _ | beaconRaw _ _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
      split_ifs at supported
      · exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
      · exact quiet_pure setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer key selectedAccept archived before supported
    | serverSend _ _ | beaconSend _ _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] at supported
      split_ifs at supported
      · exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl
      · exact quiet_query setup checks route representation created credential view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer correct key selectedAccept archived before supported rfl rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.keyed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.native_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.misrouted_challenged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingStep.misrouted_challenged
