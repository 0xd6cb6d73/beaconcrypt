-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
/-! Every actual lower send reached inside an original legacy test keeps its own private pre-send source/root snapshot. The original admissibility, SameSession and repeated shared-bit controller is executed verbatim. Both public alternatives are retained; source callback ordinal and public transcript position are distinct. No new one-test gate, authentication condition or selected-message eligibility is imposed. Erasure preserves the complete actual high execution and every failure/default reply. This collector alone is not the final all-tests freshness or security theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


structure Scope where
  handle : PqxdhDeploymentInterface.Handle
  left : Slice U8
  right : Slice U8
  outerPosition : Nat

structure Snapshot where
  scope : Scope
  query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain
  sourceOrdinal : Nat
  before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Base (n := n) configuration created credential

abbrev State := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential ×
  List (Snapshot (n := n) configuration created credential)
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

def isSend : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Bool
  | .inl (.inr (.serverSend _ _)) | .inl (.inr (.beaconSend _ _)) | .inr _ => true
  | _ => false

noncomputable def scope (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential) : Option Scope :=
  match query with
  | .test handle left right => some ⟨handle, left, right, before.2.1.transcript.length⟩
  | .fresh _ _ => none

noncomputable def note (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (past : List (Snapshot (n := n) configuration created credential)) : List (Snapshot (n := n) configuration created credential) :=
  match currentScope with
  | none => past
  | some selected => if isSend query then past ++ [⟨selected, query,
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.2).position, before.1⟩] else past

noncomputable def sourceStep (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    StateT (State (n := n) configuration created credential) ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) :=
  fun before => (fun result => (result.1, result.2, note configuration created credential currentScope query before.1 before.2)) <$>
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep configuration created credential correct query).run before.1

/-- Every lower callback executes once with the exact old result/full source state; removing only test snapshots leaves the identical computation. -/
theorem source_step_erase (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (sourceStep configuration created credential correct currentScope query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep configuration created credential correct query).run before.1 := by
  simp only [sourceStep, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- The unchanged adaptive test/fresh inner program retains exactly its complete original result and state after erasing the extra analysis snapshots. -/
theorem inner_erase (currentScope : Option Scope) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (sourceStep configuration created credential correct currentScope) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep configuration created credential correct) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (source_step_erase configuration created credential correct currentScope) work before

noncomputable def secrecy (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy) :
    StateT (State (n := n) configuration created credential) ProbComp (Option RawCtxSourceSend.Encrypted) :=
  fun before => (fun result => (result.1.1, (result.2.1.1,
    { result.2.1.2.1 with ledger := result.1.2, transcript := result.2.1.2.1.transcript ++ [⟨.inl (.inr query), result.1.1⟩] }, result.2.1.2.2), result.2.2)) <$>
    (simulateQ (sourceStep configuration created credential correct (scope configuration created credential query before.1))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds query before.1.2.1.ledger)).run before

/-- Every original test/fresh query keeps its literal shared-bit ledger and optional reply. Selection is recorded only when its unchanged inner program actually reaches a lower send. -/
theorem secrecy_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (secrecy configuration created credential correct serverKid bounds query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.secrecy configuration created credential correct serverKid bounds query).run before.1 := by
  have erased := congrArg (Functor.map (fun result :
      (Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) ×
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential =>
      (result.1.1, result.2.1,
    { result.2.2.1 with ledger := result.1.2, transcript := result.2.2.1.transcript ++ [(⟨.inl (.inr query), result.1.1⟩ : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Entry source KemSK)] }, result.2.2.2)))
      (inner_erase configuration created credential correct (scope configuration created credential query before.1)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram setup.source.crypto
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds query before.1.2.1.ledger) before)
  simpa only [secrecy, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.secrecy,
    StateT.run, Functor.map_map, Prod.map_def, id_eq] using erased

noncomputable def delegate {X : Type}
    (operation : StateT (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential) ProbComp X) :
    StateT (State (n := n) configuration created credential) ProbComp X := fun before =>
  (fun result => (result.1, result.2, before.2)) <$> operation.run before.1

noncomputable def handler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl (.inr query) => secrecy configuration created credential correct serverKid bounds query
  | query => delegate configuration created credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit query)

/-- All high ordinary, challenge, repeated test/fresh and live-read callbacks preserve the exact same actual source execution, erasing only this additional collector. -/
theorem query_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Spec (source := source) (KemSK := KemSK)).Domain) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (handler configuration created credential correct serverKid bounds bit query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit query).run before.1 := by
  rcases query with (ordinary | secrecy) | read
  · cases ordinary <;>
      simp only [handler, delegate, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']
  · exact secrecy_erase configuration created credential correct serverKid bounds secrecy before
  · simp only [handler, delegate, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- Every complete original adaptive high program has its identical full actual source/root/ledger/read result after removing the private test occurrence snapshots; there is no restriction to one test. -/
theorem program_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase configuration created credential correct serverKid bounds bit) work before

/-- Every original supported high run lifts to this collector with the identical complete old outcome, not a resampled source execution. -/
theorem program_lift (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before after : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (reply : A) (past : List (Snapshot (n := n) configuration created credential))
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit) work).run before)) :
    ∃ later, (reply, after, later) ∈ support
      ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run (before, past)) := by
  rw [← program_erase configuration created credential correct serverKid bounds bit work (before, past), support_map] at supported
  obtain ⟨result, reached, same⟩ := supported
  cases same
  exact ⟨result.2.2, reached⟩

/-- The precise actual pre-send state and source clock are recorded before running the source callback, including callbacks whose source result is failure or refusal. -/
theorem send_run (selected : Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (sending : isSend query = true) (before : State (n := n) configuration created credential) :
    (sourceStep configuration created credential correct (some selected) query).run before =
      (fun result => (result.1, result.2,
        before.2 ++ [⟨selected, query,
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2).position, before.1.1⟩])) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep configuration created credential correct query).run before.1 := by
  simp only [sourceStep, StateT.run, note, sending, ite_true]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every callback preserves all earlier private test occurrences; none is overwritten by a later same-bit test or a fresh-message operation. -/
theorem note_prefix (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (past : List (Snapshot (n := n) configuration created credential)) :
    ∃ suffix, note configuration created credential currentScope query before past = past ++ suffix := by
  cases currentScope with
  | none => exact ⟨[], by simp only [note, List.append_nil]⟩
  | some selected =>
    by_cases sending : isSend query = true
    · exact ⟨[⟨selected, query,
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.2).position, before.1⟩],
        by simp only [note, sending, ite_true]⟩
    · exact ⟨[], by simp [note, sending]⟩

/-- A supported lower source callback retains every previously recorded actual test occurrence. -/
theorem source_retained (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (snapshot : Snapshot (n := n) configuration created credential) (present : snapshot ∈ before.2)
    (supported : (reply, after) ∈ support ((sourceStep configuration created credential correct currentScope query).run before)) :
    snapshot ∈ after.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨result, _called, same⟩ := supported
  cases same
  obtain ⟨suffix, extended⟩ := note_prefix configuration created credential currentScope query before.1 before.2
  rw [extended]
  exact List.mem_append_left _ present

/-- Every reached test send records its own same-run source/root snapshot before that literal callback, independently of the callback's returned optional ciphertext. -/
theorem send_present (selected : Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (sending : isSend query = true) (before after : State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support ((sourceStep configuration created credential correct (some selected) query).run before)) :
    (⟨selected, query, (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2).position,
      before.1.1⟩ : Snapshot (n := n) configuration created credential) ∈ after.2 := by
  rw [send_run configuration created credential correct selected query sending before, support_map] at supported
  obtain ⟨result, _called, same⟩ := supported
  cases same
  simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.source_step_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.source_step_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.inner_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.inner_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.secrecy_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.secrecy_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.program_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.program_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.source_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.source_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_present
