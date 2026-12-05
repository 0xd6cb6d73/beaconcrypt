-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
/-! The original ordinary record interface runs its literal old mode/ledger compiler over the same actual joined source/root callbacks, adding only private test-send snapshots and selected live reads. Mode P preserves original Finish application bytes and its original raw-receive projection. No initial-payload challenge or private-application projection is inserted. The root/test provenance state remains analysis-only, and both exact ledger state and source read history are preserved under erasure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before := StateT.run_map project work before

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



abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential
abbrev State := RegistrationNativeLedger.State × Trace (n := n) configuration created credential
abbrev Spec (mode : PqxdhDeploymentInterface.Mode) := RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode
abbrev Legacy := RegistrationNativeLedger.State × RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential

noncomputable def eraseTrace (before : Trace (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential :=
  (before.1.1.1, before.1.2.1.history)

noncomputable def erase (before : State (n := n) configuration created credential) : Legacy (n := n) configuration created credential :=
  (before.1, eraseTrace configuration created credential before.2)

noncomputable def scope (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (before : State (n := n) configuration created credential) : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope :=
  match query with
  | .inr (.test handle left right) => some ⟨handle, left, right, before.1.transcript.length + before.2.1.2.1.reads.length⟩
  | _ => none

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
noncomputable def read (request : Request) : StateT (Trace (n := n) configuration created credential) ProbComp
    (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate configuration created credential
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation configuration created credential request)

noncomputable def handler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode) (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl query => fun before =>
      ((QueryImpl.mapStateTBase (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct
        (scope configuration created credential query before))
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
            serverKid bounds mode)).flattenStateT query).run before
  | .inr request => fun before => (fun result => (result.1, before.1, result.2)) <$>
      (read configuration created credential request).run before.2

noncomputable def original (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode) (StateT (Legacy (n := n) configuration created credential) ProbComp) :=
  ((RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential).mapStateTBase
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds mode)).flattenStateT

/-- Every actual lower source query retains the identical original callback, full source tape and read-history clock after erasing root/test metadata only. -/
theorem low_erase (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Trace (n := n) configuration created credential) :
    Prod.map id (eraseTrace configuration created credential) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct currentScope query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential (.inl query)).run
        (eraseTrace configuration created credential before) := by
  have paired := congrArg (Functor.map (fun result => (result.1, result.2, tick before.1.2.1.history)))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct query before.1.1)
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler,
    eraseTrace, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler,
    StateT.run, Functor.map_map, Prod.map_def, id_eq] using paired

/-- The complete original ledger's adaptive inner work keeps the exact source result and history under this maintained root/test representation. -/
theorem lower_erase (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : Trace (n := n) configuration created credential) :
    Prod.map id (eraseTrace configuration created credential) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep configuration created credential correct currentScope) work).run before =
      (simulateQ (fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential (.inl query)) work).run
        (eraseTrace configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (eraseTrace configuration created credential)
    (low_erase configuration created credential correct currentScope) work before

/-- Live reads preserve the literal current optional getter and actual source/read clocks of the original record profile. -/
theorem read_erase (request : Request) (before : Trace (n := n) configuration created credential) :
    Prod.map id (eraseTrace configuration created credential) <$> (read configuration created credential request).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential (.inr request)).run
        (eraseTrace configuration created credential before) := by
  simp only [read, RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
    eraseTrace, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler, StateT.run, map_pure]
  rfl

private theorem embedded :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (n := n) configuration created credential ∘ₛ
      RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec =
      (fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler configuration created credential (.inl query)) := by
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterLiveDisclosure.embed, simulateQ_spec_query]

/-- Every original core/test/fresh/read query has exactly its original mode observation and full source/ledger poststate. In particular, original mode-P Finish plaintext remains public. -/
theorem query_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain) (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$> (handler configuration created credential correct serverKid bounds mode query).run before =
      (original configuration created credential serverKid bounds mode query).run (erase configuration created credential before) := by
  rcases before with ⟨ledger, current⟩
  cases query with
  | inl query =>
    have actual := congrArg (Functor.map (fun result :
        ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query × RegistrationNativeLedger.State) ×
          RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential =>
        (result.1.1, result.1.2, result.2)))
      (lower_erase configuration created credential correct (scope configuration created credential query (ledger, current))
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds mode query).run ledger) current)
    simp only [handler, original, erase, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler,
      StateT.run, StateT.mk, Functor.map_map, Prod.map_def, id_eq,
      ← QueryImpl.simulateQ_compose, embedded] at actual ⊢
    convert actual using 1; congr 1
  | inr request =>
    have actual := congrArg (Functor.map (fun result :
        Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
          RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.State (n := n) configuration created credential =>
        (result.1, ledger, result.2)))
      (read_erase configuration created credential request current)
    simp only [handler, original, erase, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler, StateT.run, StateT.mk,
      simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq] at actual ⊢
    convert actual using 1; congr 1

/-- The entire ordinary record profile retains the original full adaptive multi-test interface and all original public observations after erasing only this private root/test instrumentation. -/
theorem program_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A) (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$> (simulateQ (handler configuration created credential correct serverKid bounds mode) work).run before =
      (simulateQ (original configuration created credential serverKid bounds mode) work).run (erase configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (erase configuration created credential)
    (query_erase configuration created credential correct serverKid bounds mode) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.low_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.low_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.lower_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.lower_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.program_erase
