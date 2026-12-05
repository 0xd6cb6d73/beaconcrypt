-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity
/-! Original record mode O/P execution maintains exact source lineage and original authentication occurrences for every repeated same-bit tested send. Public Finish outputs are unchanged. Both current and historical invariants are derived through the literal old ledger AST and actual initialized source callbacks, with no caller root/snapshot/run equations. This operational provenance does not imply semantic freshness or a cryptographic FS bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
private theorem universal {J A : Type} {spec : OracleSpec J} (work : OracleComp spec A) :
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)

noncomputable def Invariant (before : State (n := n) configuration created credential) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Invariant configuration created credential before.2 ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Invariant configuration created credential before.2

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

private theorem lower (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (safe : AllQueriesSatisfy work (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Allowed currentScope))
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Invariant configuration created credential before ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Invariant configuration created credential result.2 ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Invariant configuration created credential result.2 := by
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
      ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.source_step configuration created credential correct currentScope query
        before actual prior.1 called,
       RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.source_step configuration created credential correct currentScope query
         before actual safe.1 prior.2 called⟩ tail

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations]
  [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
/-- In either original observation mode, each test reaches only its same public handle and alternatives through the unchanged original controller. -/
theorem test_queries (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Slice U8) (before : RegistrationNativeLedger.State) :
    AllQueriesSatisfy
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds mode (.inr (.test handle left right))).run before)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.AllowedLow handle
        (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) := by
  cases mode <;> simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
    RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
    QueryImpl.apply_compose, simulateQ_spec_query, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram,
    RegistrationNativeInterface.observeFull, RegistrationNativeInterface.project,
    PqxdhDeploymentInterface.project, bind_pure_comp]
    using (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.source_queries setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds handle left right before)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem source_safe (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (before : State (n := n) configuration created credential) :
    AllQueriesSatisfy
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds mode query).run before.1)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Allowed
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential query before)) := by
  cases query with
  | inl core =>
    change AllQueriesSatisfy _ (fun _ => True)
    exact universal _
  | inr secrecy => cases secrecy with
    | fresh handle length =>
      change AllQueriesSatisfy _ (fun _ => True)
      exact universal _
    | test handle left right =>
      exact test_queries serverKid bounds mode handle left right before.1

/-- Every original record/test/fresh/read query preserves both actual source origins and all exact same-handle test occurrence scopes. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (selected : (Spec (source := source) (KemSK := KemSK) mode).Domain)
    (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK) mode).Range selected × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode selected).run before)) : Invariant configuration created credential result.2 := by
  cases selected with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact lower configuration created credential correct _ _ (source_safe configuration created credential serverKid bounds mode selected before)
      before.2 actual prior called
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
      StateT.run, map_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Original mode-P observation and repeated shared-bit testing retain every actual source birth, original authenticated root and current finite position in either role. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
      configuration created credential correct serverKid bounds mode) work).run before)) : Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current proof actual called => query configuration created credential correct serverKid bounds mode selected current actual proof called)
    work before prior result supported

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- The original ordinary record profile derives both occurrence scope and complete actual source root/position invariants internally from the literal same cold initialized constructor. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    Invariant configuration ready.initial.created ready.initial.credential result.2 := by
  apply program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds mode work _ result _ supported
  refine ⟨⟨⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.cold
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOriginsExecution.cold
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned⟩, ?_⟩, ?_⟩
  all_goals intro snapshot present; cases present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.test_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.test_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins.initialized
