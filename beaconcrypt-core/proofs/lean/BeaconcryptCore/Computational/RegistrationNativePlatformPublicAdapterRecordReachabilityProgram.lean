-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
import BeaconcryptCore.Computational.RegistrationNativeFullCompiler
/-! The tagged live-disclosure control is a complete instance of the initialized source carrier theorem: its configuration, standard-library constructor leaves, startup check and Server Ed contract fill every parameter of the generic live-disclosure reduction, so the named high live-disclosure profile of the control is literally its SDK-carrier run. For ordinary registration-command clients (adaptive programs over the public adapter's ordinary commands, embedded into the live-disclosure interface without reads, tests or fresh calls), the live-disclosure ledger frontend factors callback by callback through the original ledger frontend and the raw typed parser. Every callback returns its original mode projection of the full typed reply and records the full reply in the complete ledger. Erasing that write-only ledger leaves exactly the raw typed parser tree, and executing the original typed ordinary experiment with the tagged control's configured leaves is the configured tagged runtime on that tree, with every native and platform poststate kept. This module is operational plumbing for a reachability fixture: it proves no positivity, freshness or secrecy fact, and it assumes no whole-run correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "Ledger" => RegistrationNativeLedger.State
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
variable {n : Nat} {A : Type} {mldsa : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- The Server Ed contract built for the untagged control setup is a contract for the tagged setup: the fixed KEM tag changes no joint identity component. -/
theorem joint (sharedTag : RootOutput) (hmac : HmacSha512) :
    (taggedSetup sharedTag hmac).joint = (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).joint := rfl

/-- The tagged control's named high live-disclosure profile is its initialized SDK-carrier run, for every adaptive high client and every observer of the log-erased outcome. The control configuration, its constructor leaves, startup check and Server Ed contract instantiate every parameter of the generic reduction; no successful-run or correspondence premise is added. -/
theorem source (sharedTag : RootOutput) (hmac : HmacSha512) (identityIndex : Nat) (identifier : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (highAdversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec
        (source := control) (KemSK := Unit) mode) A)
    (highDecision : RegistrationNativeExperiment.Public →
      RustM ((A × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
        (RegistrationNativePlatformSdkReification.Backend n Unit ×
          (Unit × RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit)) → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) identityIndex identifier () bounds mode highAdversary
      (fun publication output => highDecision publication
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.eraseOutcome output)) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceExecution.commonModeProfile (n := n)
      (Tagged sharedTag hmac) objects ensureInit (serverEd hmac) identityIndex identifier () bounds mode highAdversary highDecision :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceExecution.common_mode_source (n := n)
    (Tagged sharedTag hmac) objects ensureInit (serverEd hmac) identityIndex identifier () bounds mode highAdversary highDecision).symm

/-- The ordinary registration-command interface: the public adapter's ordinary commands with their original mode replies (mode P projects only raw receive replies). -/
abbrev Ordinary (mode : PqxdhDeploymentInterface.Mode) : OracleSpec RegistrationNativePlatformPublicAdapterInterface.Spec.Domain :=
  fun query => (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range (.inl query)

/-- An ordinary command is the same ordinary query of the high live-disclosure interface; no read, test or fresh call is emitted. -/
def embed (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Ordinary mode) (OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := mldsa) (KemSK := KemSK) mode)) :=
  fun query => (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := mldsa) (KemSK := KemSK) mode).query (.inl (.inl query))

/-- The same ordinary command as a query of the original mode interface. -/
def modeEmbed (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Ordinary mode) (OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode)) :=
  fun query => (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).query (.inl query)

/-- The ledger-free native frontend: one native core query and its original mode projection. -/
def core (mode : PqxdhDeploymentInterface.Mode) : QueryImpl (Ordinary mode) (OracleComp RegistrationNativeInterface.Spec) :=
  fun query => RegistrationNativeInterface.project mode (.inl (nativeCore query)) <$>
    (RegistrationNativeInterface.Spec.query (nativeCore query) : OracleComp RegistrationNativeInterface.Spec _)

/-- The public low interface lowered to the raw typed parser. -/
noncomputable def lower (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (OracleComp TypedSpec) :=
  RegistrationNativeRawAdapter.adapter wire ∘ₛ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter

section Frontend
variable (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKid : U64)
  (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)

/-- The original complete ledger frontend on one ordinary command, with the ledger codec of the given wire. -/
noncomputable def frontend :
    QueryImpl (Ordinary mode) (StateT Ledger (OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec)) :=
  fun query => RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
    (RegistrationNativeWire.ledgerCodec wire) serverKid bounds mode (.inl query)

/-- The per-callback typed handler: the ledger frontend of one command, lowered to the raw typed parser. -/
noncomputable def handler :
    QueryImpl (Ordinary mode) (StateT Ledger (OracleComp TypedSpec)) :=
  (lower wire).mapStateTBase (frontend crypto wire serverKid bounds mode)

/-- Ordinary clients embed into the high interface through the original mode interface, so the existing no-disclosure theorems apply to them. -/
theorem embed_split (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (Ordinary mode) A) :
    simulateQ (embed (mldsa := mldsa) (KemSK := KemSK) mode) work =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := mldsa) (KemSK := KemSK) mode)
        (simulateQ (modeEmbed mode) work) := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun implementation => simulateQ implementation work)
  funext query
  rw [QueryImpl.apply_compose, modeEmbed, simulateQ_spec_query]
  rfl

/-- The live-disclosure ledger frontend on an ordinary client, from any ledger state, is the original ledger frontend with no read inserted. -/
theorem frontend_program (work : OracleComp (Ordinary mode) A) (before : Ledger) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler (source := mldsa) (KemSK := KemSK) crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds mode) (simulateQ (embed mode) work)).run before =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec)
        ((simulateQ (frontend crypto wire serverKid bounds mode) work).run before) := by
  rw [← QueryImpl.simulateQ_compose]
  have same : RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler (source := mldsa) (KemSK := KemSK) crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds mode ∘ₛ embed mode =
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec).mapStateTBase
        (frontend crypto wire serverKid bounds mode) := by
    funext query ledger
    rw [QueryImpl.apply_compose, embed, simulateQ_spec_query]
    rfl
  rw [same, ← QueryImpl.simulateQ_mapStateTBase_run]

/-- The complete live-disclosure ledger program of an ordinary client, with the given wire's ledger codec, is the read-free embedding of its callback-wise original frontend from the empty ledger. -/
theorem program (work : OracleComp (Ordinary mode) A) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program (source := mldsa) (KemSK := KemSK) crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds mode (simulateQ (embed mode) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec)
        ((simulateQ (frontend crypto wire serverKid bounds mode) work).run RegistrationNativeLedger.empty) :=
  frontend_program crypto wire serverKid bounds mode work RegistrationNativeLedger.empty

/-- Lowering the frontend program to the raw typed parser is the callback-wise typed handler program, from any ledger state. -/
theorem compile (work : OracleComp (Ordinary mode) A) (before : Ledger) :
    simulateQ (lower wire) ((simulateQ (frontend crypto wire serverKid bounds mode) work).run before) =
      (simulateQ (handler crypto wire serverKid bounds mode) work).run before := by
  rw [handler, ← QueryImpl.simulateQ_mapStateTBase_run]

private theorem lower_core (wire : RegistrationNativeWire.Wire) (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    {B : Type} (f : RegistrationNativeInterface.Spec.Range (nativeCore selected) → B) :
    simulateQ (lower wire) (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (f <$> (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _))) =
      f <$> RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _) := by
  rw [simulateQ_map, simulateQ_map, lower, QueryImpl.simulateQ_compose, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLedgerCompile.query_native _
      (RegistrationNativePlatformPublicAdapterLedgerScope.source_core selected)]
  rfl

private theorem frontend_query (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) (before : Ledger) :
    (frontend crypto wire serverKid bounds mode selected).run before =
      simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
        ((fun reply => (RegistrationNativeInterface.project mode (.inl (nativeCore selected)) reply,
          RegistrationNativeLedger.record before ⟨.inl (nativeCore selected), reply⟩)) <$>
          (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _)) := by
  cases mode with
  | O =>
    simp only [frontend, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
      simulateQ_spec_query]
    rfl
  | P =>
    simp only [frontend, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, RegistrationNativePlatformPublicAdapterInterface.modeAdapter,
      simulateQ_spec_query]
    change (simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
      (RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds))
      (RegistrationNativeInterface.observeFull (.inl (nativeCore selected)))).run before = _
    rw [RegistrationNativeInterface.observe_project, simulateQ_map, simulateQ_spec_query, StateT.run_map]
    change _ <$> simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      ((fun reply => (reply, RegistrationNativeLedger.record before ⟨.inl (nativeCore selected), reply⟩)) <$>
        (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _)) = _
    simp only [simulateQ_map, Functor.map_map]

/-- Each ordinary callback makes exactly one raw typed query; it returns the original mode projection of the full reply and appends the full reply to the complete ledger. -/
theorem query (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) (before : Ledger) :
    (handler crypto wire serverKid bounds mode selected).run before =
      (fun reply => (RegistrationNativeInterface.project mode (.inl (nativeCore selected)) reply,
        RegistrationNativeLedger.record before ⟨.inl (nativeCore selected), reply⟩)) <$>
        RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _) := by
  change simulateQ (lower wire) ((frontend crypto wire serverKid bounds mode selected).run before) = _
  rw [frontend_query, lower_core]

/-- The ledger is write-only for ordinary clients: erasing it from the callback-wise typed program, from any ledger state, leaves exactly the raw typed parser tree of the ledger-free frontend. -/
theorem typed (work : OracleComp (Ordinary mode) A) (before : Ledger) :
    Prod.fst <$> (simulateQ (handler crypto wire serverKid bounds mode) work).run before =
      RegistrationNativeRawAdapter.compile wire (simulateQ (core mode) work) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure, RegistrationNativeRawAdapter.compile]
  | query_bind selected next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query, bind_map_left]
    simp only [RegistrationNativeRawAdapter.compile, core, simulateQ_bind, bind_map_left]
    apply bind_congr
    intro reply
    exact ih _ _

/-- From the empty ledger, the callback-wise typed program is the original full typed compiler on the ordinary client's original mode program. -/
theorem compiled (work : OracleComp (Ordinary mode) A) :
    (simulateQ (handler crypto wire serverKid bounds mode) work).run RegistrationNativeLedger.empty =
      RegistrationNativeFullCompiler.compile crypto wire serverKid bounds mode
        (RegistrationNativePlatformPublicAdapterInterface.compile mode (simulateQ (modeEmbed mode) work)) := by
  have composed : frontend crypto wire serverKid bounds mode =
      RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
        (RegistrationNativeWire.ledgerCodec wire) serverKid bounds mode ∘ₛ modeEmbed mode := by
    funext query
    rw [QueryImpl.apply_compose, modeEmbed, simulateQ_spec_query]
    rfl
  rw [← compile, composed, QueryImpl.simulateQ_compose,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.original_program]
  exact RegistrationNativePlatformPublicAdapterLedgerCompile.program_typed crypto wire serverKid bounds mode _

/-- Executing the callback-wise typed program with any typed interpreter keeps every native and platform poststate when the write-only ledger is erased. -/
theorem run {N P : Type} (implementation : QueryImpl TypedSpec (StateT N (StateT P ProbComp)))
    (work : OracleComp (Ordinary mode) A) (ledger : Ledger) (before : N) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
      (((simulateQ implementation ((simulateQ (handler crypto wire serverKid bounds mode) work).run ledger)).run before).run previous) =
      ((simulateQ implementation (RegistrationNativeRawAdapter.compile wire (simulateQ (core mode) work))).run before).run previous := by
  rw [← typed crypto wire serverKid bounds mode work ledger]
  simp only [simulateQ_map, StateT.run_map]

end Frontend

/-- The original typed ordinary experiment with the tagged control's configured leaves, on any ordinary client, is the configured tagged runtime on the ledger-free raw typed tree, with the complete native and platform poststate. -/
theorem ordinary (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential control)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Ordinary mode) A) (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
      ((RegistrationNativePlatformOrdinaryExperiment.run (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created control owned
        (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
        (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
        (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets)
        bounds mode (RegistrationNativePlatformPublicAdapterInterface.compile mode (simulateQ (modeEmbed mode) work)) before).run previous) =
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned)
        (RegistrationNativeRawAdapter.compile (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
          (simulateQ (core mode) work))).run before).run previous := by
  rw [← run (taggedSetup sharedTag hmac).source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) created.server.server.metadata.sender bounds mode
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned)
    work RegistrationNativeLedger.empty before previous, compiled]
  rfl

/-- For a read-free ordinary client and any observer of the client's value and complete ledger, the tagged control's named high live-disclosure profile is the original typed ordinary experiment with the control's configured leaves on the client's original mode program. This composes the existing no-disclosure, ledger-marginal, extracted-source and ordinary-experiment theorems; no correspondence premise is added. -/
theorem source_ordinary (sharedTag : RootOutput) (hmac : HmacSha512) (identityIndex : Nat) (identifier : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (client : RegistrationNativeExperiment.Public → OracleComp (Ordinary mode) A) (decision : A × Ledger → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode (fun publication => simulateQ (embed (mldsa := control) (KemSK := Unit) mode) (client publication))
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => decision value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1) =
    RegistrationNativePlatformOrdinaryExperiment.profile (n := n)
      (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
      RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation control
      ensureInit identityIndex identifier
      (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
      (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
      (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds mode
      (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (simulateQ (modeEmbed mode) (client publication)))
      (fun result => decision (result.1, result.2.1)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have split : (fun publication => simulateQ (embed (mldsa := control) (KemSK := Unit) mode) (client publication)) =
      fun publication => simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := control) (KemSK := Unit) mode)
        (simulateQ (modeEmbed mode) (client publication)) := funext fun publication => embed_split mode (client publication)
  (congrArg (fun adversary => RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode adversary
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => decision value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)) split).trans
  ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode (fun publication => simulateQ (modeEmbed mode) (client publication))
      (fun _ value _ => decision value)).trans
  ((RegistrationNativePlatformPublicAdapterExecution.profile_ledger (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode (fun publication => simulateQ (modeEmbed mode) (client publication))
      (fun result => decision result.1)).trans
  ((RegistrationNativePlatformPublicAdapterLedgerExecution.profile_source (n := n) (Tagged sharedTag hmac)
      objects ensureInit (serverEd hmac) identityIndex identifier () bounds mode (fun publication => simulateQ (modeEmbed mode) (client publication))
      (fun result => decision result.1) (fun result => decision (result.1, result.2.1)) (fun _ _ _ _ _ => rfl)).trans
  (RegistrationNativePlatformExtractedExperiment.profile_source
      (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
      RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation control
      ensureInit identityIndex identifier
      (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
      (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
      (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds mode
      (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (simulateQ (modeEmbed mode) (client publication)))
      (fun result => decision (result.1, result.2.1)) (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional))))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.modeEmbed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.modeEmbed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.frontend_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.frontend_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source_ordinary
