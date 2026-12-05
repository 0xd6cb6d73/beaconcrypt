-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal
/-! Counter coupling of the KEM-first routing on the real archival execution. The indexed KEM-first compiler (`ArchivalIndexedEarly.compile`) routes the KEM encapsulations of an exposed Low callback to the challenge channel. Under the real implementation `ArchivalIndexedReal.implementation`, instantiated with the actual archival service `ArchivalKemInterface.ambientService` and the actual extractor, the challenge channel is answered by a genuine encapsulation, so the routed run is the actual source run. This module counts the challenge-channel queries of that run with `KemTargetRoutingCounting.counted` and couples the count with the native parsed-accept counter.

`typed_real` states the exact native counter law of one typed callback, and `low_coupling` proves, for every Low callback, both routing modes and every supported counted run started from a client whose uniform analysis coordinate is already masked (every client read by the template's `Get` is): the final client is masked again, the parsed-accept counter does not decrease, and the number of challenge-channel queries is at most the increase of the counter. The proof goes down to each typed callback, where the routed run is identified with the packed native handler through the existing refinement chain (`KemRouting.program_source`, `ArchivalRootKemInterface.program_source`, `ArchivalRootServer.program_real` under `SourceRootCorrect`, `ArchivalRootTyped.query_real`, `ArchivalKemTyped.query_source`), and the native counter law `KemTargetRoutingCounter.typed_counter` and the typed footprint `KemTargetRoutingFootprint.handler_encapsulations` apply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation (Encapsulates)
open RegistrationNativePlatformPublicAdapterKemTargetRouting (Challenged)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting (counted counted_support counted_bound run_invariant)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Routed" => RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient (n := n) (source := source) (E := E)
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State

private theorem accept_iff (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept query ↔
      RegistrationNativeSecretWordTargetCounter.isAccept query = true := by
  rcases query with coin | command
  · simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept, RegistrationNativeSecretWordTargetCounter.isAccept]
  · cases command <;> simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept,
      RegistrationNativeSecretWordTargetCounter.isAccept]

private theorem exposed_step (query : (RootSpec).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) true query).IsQueryBoundP
      (Challenged (ambient := Routed) (KemSK := KemSK)) (if Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK) query then 1 else 0) := by
  rcases query with (query | (query | key)) | query <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, RegistrationNativeKemRouting.route,
      isQueryBoundP_query_iff, Challenged, Encapsulates]

private theorem quiet_step (query : (RootSpec).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) false query).IsQueryBoundP
      (Challenged (ambient := Routed) (KemSK := KemSK)) (if False then 1 else 0) := by
  rcases query with (query | (query | key)) | query <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, RegistrationNativeKemRouting.route,
      isQueryBoundP_query_iff, Challenged]

private theorem typed_challenges (setup : Setup base KemSK) (checks : Checks) (exposed : Bool)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks
        RegistrationNativeConcreteCodec.wire query)).IsQueryBoundP (Challenged (ambient := Routed) (KemSK := KemSK))
      (if exposed = true ∧ RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept query then 1 else 0) := by
  cases exposed with
  | true =>
    have bound := RawCtxSourceOpen.simulate_bound _ _ _ _ _
      (RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.handler_encapsulations (n := n) (source := source) (E := E)
        (KemSK := KemSK) setup checks RegistrationNativeConcreteCodec.wire query) exposed_step
    simpa only [true_and] using bound
  | false =>
    have bound := RawCtxSourceOpen.simulate_bound _ (fun _ => False) _
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks
        RegistrationNativeConcreteCodec.wire query) 0 (isQueryBoundP_false _ _) quiet_step
    simpa only [Bool.false_eq_true, false_and, ite_false] using bound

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
  RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer

local notation "real" => RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation (n := n) (source := source) (E := E) (P := P)
  setup service (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

local notation "typedHandler" => RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks
  RegistrationNativeConcreteCodec.wire

/-- Exact native counter law of one typed callback on the real archival KEM-first execution: from a masked client, in either routing mode, every supported run ends with the projection of a native state whose parsed-accept counter is the old counter plus one exactly when the callback is a typed Server accept. -/
theorem typed_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (exposed : Bool)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (client : Client) (previous : P) (book : Book)
    (pool : PqxdhLiveKemBirth.Pool KemSK) (masked : RegistrationNativeKemServerState.mask client = client)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK))
    (supported : result ∈ support ((simulateQ real
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (typedHandler query))).run (((client, previous), book), pool))) :
    ∃ final : RegistrationNativeExperiment.State n KemSK source,
      final.parsedAccepts = client.parsedAccepts + (RegistrationNativeSecretWordTargetCounter.isAccept query).toNat ∧
        result.2.1.1.1 = RegistrationNativeKemServerState.project final := by
  have routed := RegistrationNativeKemRouting.program_source setup.baseImpl setup.kem
    (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup service (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    exposed (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile (typedHandler query))
    (((client, previous), book), pool)
  have reassociated := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.program_source setup service
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac) (typedHandler query) (((client, previous), pool), book)
  have unfolded : (simulateQ real
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (typedHandler query))).run (((client, previous), book), pool) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
          (RegistrationNativeKemInterface.source setup.baseImpl setup.kem
            (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E)) service)
          setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) (typedHandler query)).run (((client, previous), pool), book) := by
    rw [RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, QueryImpl.simulateQ_compose]
    exact routed.trans reassociated
  rw [unfolded, support_map] at supported
  obtain ⟨middle, reached, rfl⟩ := supported
  have erasedRun := RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real
    (RegistrationNativeKemInterface.source setup.baseImpl setup.kem
      (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E)) service)
    setup correct (typedHandler query) (((client, previous), pool), book)
  rw [RegistrationNativePlatformPublicAdapterArchivalRootTyped.query_real] at erasedRun
  have stateEq : RegistrationNativePlatformPublicAdapterArchivalKemNative.project
      (RegistrationNativeKemServerState.toNative client pool, previous) = ((client, previous), pool) := by
    change ((RegistrationNativeKemServerState.mask client, previous), pool) = ((client, previous), pool)
    rw [masked]
  have nativeRun := RegistrationNativePlatformPublicAdapterArchivalKemTyped.query_source setup checks RegistrationNativeConcreteCodec.wire
    route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    query (RegistrationNativeKemServerState.toNative client pool) previous
  rw [stateEq] at nativeRun
  have projected : (middle.1, middle.2.1) ∈ support (Prod.map id Prod.fst <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (RegistrationNativeKemInterface.source setup.baseImpl setup.kem
          (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E)) service)
        setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) (typedHandler query)).run (((client, previous), pool), book)) := by
    rw [support_map]
    exact ⟨middle, reached, rfl⟩
  rw [erasedRun] at projected
  change (middle.1, middle.2.1) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation setup checks
    RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer) (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks
      RegistrationNativeConcreteCodec.wire query)).run ((client, previous), pool)) at projected
  rw [nativeRun, support_map] at projected
  obtain ⟨native, nativeReached, nativeEq⟩ := projected
  refine ⟨native.2.1, ?_, ?_⟩
  · exact RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter.typed_counter setup checks RegistrationNativeConcreteCodec.wire
      route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      query _ native nativeReached
  · exact (congrArg (fun outcome => outcome.2.1.1) nativeEq).symm

private theorem typed_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (exposed : Bool)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (masked : RegistrationNativeKemServerState.mask before.1.1.1.1 = before.1.1.1.1)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Challenged (ambient := Routed) (KemSK := KemSK)) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (typedHandler query))).run before)) :
    RegistrationNativeKemServerState.mask result.2.1.1.1.1 = result.2.1.1.1.1 ∧
      before.1.1.1.1.parsedAccepts ≤ result.2.1.1.1.1.parsedAccepts ∧
      result.2.2 + before.1.1.1.1.parsedAccepts ≤ before.2 + result.2.1.1.1.1.parsedAccepts := by
  rcases before with ⟨⟨⟨⟨client, previous⟩, book⟩, pool⟩, count⟩
  have bound := counted_bound _ _ _ _ (typed_challenges setup checks exposed query) _ result supported
  have projected := counted_support _ _ _ _ result supported
  obtain ⟨final, counter, same⟩ := typed_real setup checks route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer correct exposed query client previous book pool masked
    (result.1, result.2.1) projected
  change result.2.1.1.1.1 = RegistrationNativeKemServerState.project final at same
  rw [same]
  refine ⟨rfl, ?_, ?_⟩
  · change client.parsedAccepts ≤ final.parsedAccepts
    omega
  · change result.2.2 + client.parsedAccepts ≤ count + final.parsedAccepts
    by_cases hit : RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept query
    · have flag := (accept_iff query).1 hit
      rw [flag] at counter
      simp only [Bool.toNat_true] at counter
      have : result.2.2 ≤ count + 1 := by
        refine bound.trans ?_
        split_ifs <;> simp
      omega
    · have flag : RegistrationNativeSecretWordTargetCounter.isAccept query = false := by
        cases value : RegistrationNativeSecretWordTargetCounter.isAccept query
        · rfl
        · exact absurd ((accept_iff query).2 value) hit
      rw [flag] at counter
      simp only [Bool.toNat_false, Nat.add_zero] at counter
      have : result.2.2 ≤ count := by
        simpa only [hit, and_false, ite_false, Nat.add_zero] using bound
      omega

/-- Counter coupling of one Low callback on the counted real archival execution: from a masked client, in either routing mode, every supported run ends with a masked client, never decreases the parsed-accept counter, and issues at most as many challenge-channel queries as the counter increases. -/
theorem low_coupling (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (exposed : Bool)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (masked : RegistrationNativeKemServerState.mask before.1.1.1.1 = before.1.1.1.1)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Challenged (ambient := Routed) (KemSK := KemSK)) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query))).run before)) :
    RegistrationNativeKemServerState.mask result.2.1.1.1.1 = result.2.1.1.1.1 ∧
      before.1.1.1.1.parsedAccepts ≤ result.2.1.1.1.1.parsedAccepts ∧
      result.2.2 + before.1.1.1.1.parsedAccepts ≤ before.2 + result.2.1.1.1.1.parsedAccepts := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootTyped.free at supported
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at supported
  refine run_invariant _ (fun state => RegistrationNativeKemServerState.mask state.1.1.1.1 = state.1.1.1.1)
    (fun first second => first.1.1.1.1.parsedAccepts ≤ second.1.1.1.1.parsedAccepts ∧
      second.2 + first.1.1.1.1.parsedAccepts ≤ first.2 + second.1.1.1.1.parsedAccepts)
    (fun state => ⟨le_refl _, le_refl _⟩) (fun first second third left right => ⟨left.1.trans right.1, by omega⟩) ?_ _ before masked result supported
  intro typedQuery current holds outcome reached
  rw [QueryImpl.apply_compose] at reached
  have step := typed_step setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer correct exposed typedQuery current holds outcome
    (by rw [QueryImpl.simulateQ_compose] at reached; exact reached)
  exact ⟨step.1, step.2.1, step.2.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.low_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.low_coupling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.typed_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.typed_real
