-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope
/-! Every accumulated test snapshot is tied to that test's own public handle and one of its two public alternatives. The property is derived from the unchanged actual legacy/source AST through every inner callback and all high operations; it is not supplied as a caller event or a one-test restriction. Private chosen payloads remain private. The target lineage and cryptographic freshness of each occurrence are separate predicates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
private theorem universal {I A : Type} {spec : OracleSpec I} (work : OracleComp spec A) :
    AllQueriesSatisfy work (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope Snapshot State Spec)

noncomputable def Valid (snapshot : Snapshot (n := n) configuration created credential) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.AllowedLow snapshot.scope.handle
    (TranscriptAuthParts.absSlice snapshot.scope.left) (TranscriptAuthParts.absSlice snapshot.scope.right) snapshot.query

noncomputable def Invariant (current : State (n := n) configuration created credential) : Prop :=
  ∀ snapshot ∈ current.2, Valid configuration created credential snapshot

def Allowed (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Prop :=
  match currentScope with
  | none => True
  | some currentScope => RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.AllowedLow currentScope.handle
      (TranscriptAuthParts.absSlice currentScope.left) (TranscriptAuthParts.absSlice currentScope.right) query

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem noted (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) (prior : Invariant configuration created credential before)
    (safe : Allowed currentScope query) :
    ∀ snapshot ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note
      configuration created credential currentScope query before.1 before.2, Valid configuration created credential snapshot := by
  cases currentScope with
  | none => exact prior
  | some currentScope =>
    by_cases sending : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query = true
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending, ite_true, List.mem_append, List.mem_singleton]
      intro snapshot found
      rcases found with old | same
      · exact prior snapshot old
      · cases same
        exact safe
    · simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending,
        Bool.false_eq_true, ite_false, Invariant] using prior

/-- Each callback of the actual scoped source test program keeps every recorded occurrence tied to its public handle and alternatives. -/
theorem source_step (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State (n := n) configuration created credential)
    (safe : Allowed currentScope query) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) : Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  exact noted configuration created credential currentScope query before prior safe

private theorem inner (currentScope : Option Scope) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (safe : AllQueriesSatisfy work (Allowed currentScope))
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope) work).run before)) : Invariant configuration created credential result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, tail⟩ := supported
    exact ih actual.1 (safe.2 actual.1) actual.2 result
      (source_step configuration created credential correct currentScope query before actual safe.1 prior called) tail

/-- The literal repeated-test controller internally proves the safety of all collected occurrences. Fresh-message operations add no test occurrence. -/
theorem secrecy (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : State (n := n) configuration created credential)
    (result : Option RawCtxSourceSend.Encrypted × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.secrecy
      configuration created credential correct serverKid bounds query).run before)) : Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.secrecy, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  cases query with
  | test handle left right =>
    exact inner configuration created credential correct _ _
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.source_queries setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds handle left right before.1.2.1.ledger) before actual prior called
  | fresh handle length => exact inner configuration created credential correct none _ (universal _) before actual prior called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem delegated {X : Type}
    (operation : StateT (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential) ProbComp X)
    (before : State (n := n) configuration created credential) (result : X × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate
      configuration created credential operation).run before)) : Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate, StateT.run, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  exact prior

/-- All high operations preserve exact test-handle/alternative scope without adding public eligibility gates or narrowing the shared-bit interface. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler
      configuration created credential correct serverKid bounds bit selected).run before)) : Invariant configuration created credential result.2 := by
  rcases selected with (ordinary | secrecyQuery) | read
  · cases ordinary <;> exact delegated configuration created credential _ before result prior supported
  · exact secrecy configuration created credential correct serverKid bounds secrecyQuery before result prior supported
  · exact delegated configuration created credential _ before result prior supported

/-- The complete adaptive collector retains only actual original same-handle alternative test sends, even when continuation choices depend on disclosures. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler
      configuration created credential correct serverKid bounds bit) work).run before)) : Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current proof actual called => query configuration created credential correct serverKid bounds bit selected current actual proof called)
    work before prior result supported

/-- Starting with an empty private collector discharges the entire scope invariant internally, with no caller-supplied occurrence or safety list. -/
theorem empty (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler
      configuration created credential correct serverKid bounds bit) work).run (before, []))) :
    Invariant configuration created credential result.2 :=
  program configuration created credential correct serverKid bounds bit work (before, []) result (fun _ present => by cases present) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.secrecy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.empty
