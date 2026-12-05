-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition
/-! Which key the KEM-first challenge channel receives on the real archival execution. For a Low callback `query`, `expected crypto query` is the verified PQ key read from the raw accept bytes (`KemTargetRoutingEncapsulation.acceptKey`) when the callback is a Server accept, and `none` otherwise. A challenge-channel query is `Misrouted` for an expected key when it does not carry exactly that key.

`low_key` proves that on every supported real run of a compiled Low callback, in either routing mode and from every state, no challenge-channel query is misrouted for the callback's own expected key: a non-accept callback never reaches the challenge channel, and an accept callback reaches it only with the PQ key of the credential that the actual archival authentication accepted, which is the verified key of the accept bytes (`KemTargetRoutingEncapsulation.accepted_key`, `afterAuthentication_key`). `program_key` lifts this to the whole archival selection program with a per-callback counter (`windowed`), which erases to the same real run (`windowed_project`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca (MlKem768PublicKey)
open RegistrationNativePlatformPublicAdapterKemTargetRouting (Challenged)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation (Encapsulates Stray acceptKey)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting (counted counted_support counted_bound)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Routed" => RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient (n := n) (source := source) (E := E)
local notation "RoutedSpec" => RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "Template" => RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)

/-- The verified PQ key of a Low Server-accept callback's raw bytes, and `none` for every other Low callback. -/
noncomputable def expected (crypto : Pqxdh.Crypto) : (Low).Domain → Option MlKem768PublicKey
  | .inl (.inr (.accept raw)) => acceptKey crypto (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
      (TranscriptAuthParts.absSlice raw)
  | _ => none

/-- A challenge-channel query whose key is not the expected key. -/
def Misrouted (key : Option MlKem768PublicKey) : (RoutedSpec).Domain → Prop
  | .inr (.inr requested) => key ≠ some requested
  | _ => False

noncomputable instance misroutedDecidable (key : Option MlKem768PublicKey) :
    DecidablePred (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key) := Classical.decPred _

private theorem misrouted_challenged (key : Option MlKem768PublicKey) (query : (RoutedSpec).Domain)
    (hit : Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key query) : Challenged (ambient := Routed) (KemSK := KemSK) query := by
  rcases query with query | (query | requested)
  · exact hit
  · exact hit
  · trivial

private theorem quiet_bound {Result : Type} (key : Option MlKem768PublicKey) (exposed : Bool) (work : OracleComp (RootSpec) Result)
    (bounded : work.IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
      work).IsQueryBoundP (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key) 0 := by
  refine IsQueryBoundP.of_imp (fun query hit => misrouted_challenged key query hit) ?_
  refine RawCtxSourceOpen.simulate_bound _ _ _ _ 0 bounded (fun query => ?_)
  rcases query with (query | (query | requested)) | query <;> cases exposed <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, RegistrationNativeKemRouting.route,
      isQueryBoundP_query_iff, Challenged, Encapsulates]

private theorem stray_bound {Result : Type} (key : MlKem768PublicKey) (exposed : Bool) (work : OracleComp (RootSpec) Result)
    (bounded : work.IsQueryBoundP (Stray (n := n) (source := source) (E := E) (KemSK := KemSK) key) 0) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
      work).IsQueryBoundP (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) (some key)) 0 := by
  refine RawCtxSourceOpen.simulate_bound _ _ _ _ 0 bounded (fun query => ?_)
  rcases query with (query | (query | requested)) | query <;> cases exposed <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, RegistrationNativeKemRouting.route,
      isQueryBoundP_query_iff, Misrouted, Stray, eq_comm]
  all_goals intro hit; simp [hit]

private theorem modify_quiet (change : Client → Client) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemServerInterface.modify (KemSK := KemSK) change))).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 := by
  simp [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    isQueryBoundP_query_bind_iff, isQueryBoundP_query_iff, Encapsulates]

private theorem current_quiet (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.current (n := n) (source := source) (KemSK := KemSK) query).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.current, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, isQueryBoundP_query_iff, Encapsulates]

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

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin

local notation "service" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks
  RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer

local notation "real" => RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation (n := n) (source := source) (E := E) (P := P)
  setup service (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

private theorem authenticate_step (key : Option MlKem768PublicKey) (exposed : Bool) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (client : Client) (previous : P) (book : Book) (pool : PqxdhLiveKemBirth.Pool KemSK) (count : Nat) :
    (simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.current (n := n) (source := source) (KemSK := KemSK)
          (.authenticate pin packet)))).run ((((client, previous), book), pool), count) =
      (fun outcome => (outcome.1, ((((outcome.2.1, outcome.2.2), book), pool), count))) <$>
        (service (.inr (.authenticate pin packet))).run (client, previous) := by
  simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.current, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, RegistrationNativeKemRouting.route, counted,
    RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation, RegistrationNativePlatformPublicAdapterArchivalIndexedReal.other,
    RegistrationNativeKemInterface.source, RegistrationNativeKemRouting.publicAmbient, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other,
    StateT.run, Misrouted, Functor.map_map]

private theorem pure_count {Result : Type} (key : Option MlKem768PublicKey) (value : Result)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat) (result : Result × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key) real)
      (pure value : OracleComp (RoutedSpec) Result)).run before)) : result.2.2 ≤ before.2 := by
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst supported
  exact le_refl _


attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication
  RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService

private theorem accept_key (exposed : Bool) (raw : Pqxdh.Bytes) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : RustM (Option Nat) × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK)
      (acceptKey setup.source.crypto (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) raw)) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet))).run before)) :
    result.2.2 ≤ before.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept RegistrationNativePlatformPublicAdapterArchivalRootServer.accept at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨first, firstReached, second, secondReached, rest⟩ := supported
  have one := counted_bound _ _ _ 0 (quiet_bound _ exposed _ (modify_quiet _)) _ first firstReached
  have two := counted_bound _ _ _ 0 (quiet_bound _ exposed _ (current_quiet .pin)) _ second secondReached
  rcases second with ⟨pin, ⟨⟨⟨⟨client, previous⟩, book⟩, pool⟩, count⟩⟩
  change count ≤ first.2.2 + 0 at two
  suffices result.2.2 ≤ count by omega
  rcases pin with pin | _ | _
  · rcases pin with _ | pin
    · exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer _ _ _ result rest
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at rest
      obtain ⟨checked, checkedReached, rest⟩ := rest
      rw [authenticate_step, support_map] at checkedReached
      obtain ⟨⟨reply, after⟩, serviceReached, same⟩ := checkedReached
      subst same
      rcases reply with ⟨events, outcome⟩ | _ | _
      · cases outcome with
        | Accepted authenticated =>
          have keyed := RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.accepted_key setup checks
            RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation reserveRegistration reservePeer
            reserveFrame erased helper writer pin RegistrationNativeConcreteCodec.wire raw packet decoded (client, previous) after events
            authenticated serviceReached
          refine counted_bound _ _ _ 0 ?_ _ result rest
          rw [keyed]
          exact stray_bound _ exposed _
            (RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.afterAuthentication_key checks packet authenticated)
        | _ =>
          exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
            reserveFrame erased helper writer _ _ _ result rest
      · exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
          reserveFrame erased helper writer _ _ _ result rest
      · exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
          reserveFrame erased helper writer _ _ _ result rest
  · exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer _ _ _ result rest
  · exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer _ _ _ result rest

private theorem quiet_low (key : Option MlKem768PublicKey) (exposed : Bool) (query : (Low).Domain)
    (other : ¬ RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.LowAccept query)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : (Low).Range query × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) key) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query))).run before)) :
    result.2.2 ≤ before.2 := by
  have bounded := RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.low_encapsulations (n := n) (source := source) (E := E)
    (KemSK := KemSK) setup checks query
  simp only [other, ↓reduceIte] at bounded
  exact counted_bound _ _ _ 0 (quiet_bound key exposed _ bounded) _ result supported

private theorem accept_low (exposed : Bool) (raw : Slice U8)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : (Low).Range (.inl (.inr (.accept raw))) × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK)
      (expected setup.source.crypto (.inl (.inr (.accept raw))))) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks
          (.inl (.inr (.accept raw)))))).run before)) :
    result.2.2 ≤ before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query, expected,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand] at supported
  rcases decode : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with _ | packet
  · simp only [RegistrationNativeRawAdapter.adapter, decode] at supported
    exact pure_count setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer _ _ _ result supported
  · simp only [RegistrationNativeRawAdapter.adapter, decode, simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map,
      Set.mem_image] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    exact accept_key setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer exposed _ packet decode before inner reached

private theorem low_key (exposed : Bool) (query : (Low).Domain)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : (Low).Range query × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK)
      (expected setup.source.crypto query)) real)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query))).run before)) :
    result.2.2 ≤ before.2 := by
  rcases query with (coin | command) | refused
  · refine quiet_low setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer _ exposed _ ?_ before result supported
    simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore,
      PqxdhDeploymentCompileBudget.commandKind]
  · cases command with
    | accept raw =>
      exact accept_low setup checks route representation created credential view failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer exposed raw before result supported
    | _ =>
      refine quiet_low setup checks route representation created credential view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer _ exposed _ ?_ before result supported
      simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
        RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentCompileBudget.commandKind]
  · refine quiet_low setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer _ exposed _ ?_ before result supported
    cases refused <;> simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.LowAccept,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentCompileBudget.commandKind]

local notation "compiled" => RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E)
  (KemSK := KemSK) setup checks

/-- The expected key of an indexed template query: that of its Low callback, and `none` for Native reads and post queries. -/
noncomputable def expectedAt (crypto : Pqxdh.Crypto) : (Template).Domain → Option MlKem768PublicKey
  | .inl (_, query) => expected crypto query
  | .inr _ => none

/-- Per-callback instrumentation of the real archival KEM-first run: each compiled template query runs on the real implementation and counts the challenge-channel queries that do not carry its own expected key. -/
noncomputable def windowed (selectedAccept : Nat) :
    QueryImpl (Template) (StateT (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat) ProbComp) := fun query =>
  simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK) (expectedAt setup.source.crypto query)) real)
    (compiled selectedAccept query)

/-- Erasing the per-callback counter gives exactly the real archival KEM-first run of the compiled template program. -/
theorem windowed_project (selectedAccept : Nat) (work : OracleComp (Template) Value)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat) :
    Prod.map id Prod.fst <$> (simulateQ (windowed setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept) work).run before =
      (simulateQ real (simulateQ (compiled selectedAccept) work)).run before.1 := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun query current =>
    RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_project _ _ _ current) work before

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

private theorem template_step (selectedAccept : Nat) (query : (Template).Domain)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : (Template).Range query × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((windowed setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept query).run before)) :
    result.2.2 ≤ before.2 := by
  rcases query with ⟨ordinal, low⟩ | other
  · change result ∈ support ((simulateQ (counted (Misrouted (n := n) (source := source) (E := E) (KemSK := KemSK)
      (expected setup.source.crypto low)) real) (compiled selectedAccept (.inl (ordinal, low)))).run before) at supported
    rw [low_compiled] at supported
    exact low_key setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer _ low before result supported
  · have bounded := RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges (n := n) (source := source) (E := E)
      (KemSK := KemSK) setup checks selectedAccept (.inr other)
    simp only [RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.WindowAccept, ↓reduceIte] at bounded
    exact counted_bound _ _ _ 0 (IsQueryBoundP.of_imp (fun routed hit => misrouted_challenged _ routed hit) bounded) _ result supported

/-- No misrouted challenge on the real archival KEM-first execution: for every adaptive indexed template program and every selected ordinal, on every supported run with the per-callback counter, no compiled callback sends a challenge-channel query with a key other than its own expected key (the verified PQ key of its raw accept bytes). -/
theorem template_key (selectedAccept : Nat) (work : OracleComp (Template) Value)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : Value × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (windowed setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept) work).run before)) :
    result.2.2 ≤ before.2 :=
  (RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.run_invariant _ (fun _ => True) (fun first second => second.2 ≤ first.2)
    (fun _ => le_refl _) (fun _ _ _ left right => right.trans left)
    (fun query current _ outcome reached => ⟨trivial, template_step setup checks route representation created credential view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept query current outcome reached⟩)
    work before trivial result supported).2

/-- The archival KEM-first selection (`ArchivalIndexedSelection.program`) for every public budget and selected Accept ordinal: the per-callback instrumentation of its template erases to exactly the real run of the program, and on every supported instrumented run started at zero no challenge-channel query carries a key other than the expected key of the callback that issued it. -/
theorem program_key (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept : Fin budget.accept)
    (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) :
    Prod.map id Prod.fst <$> (simulateQ (windowed setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept.val)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.template setup bounds mode first after past initial)).run (before, 0) =
      (simulateQ real (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after
        budget past initial selectedAccept)).run before ∧
    ∀ result ∈ support ((simulateQ (windowed setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept.val)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.template setup bounds mode first after past initial)).run (before, 0)),
      result.2.2 = 0 :=
  ⟨windowed_project setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer selectedAccept.val _ (before, 0),
    fun result supported => Nat.le_zero.mp (template_key setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedAccept.val _ (before, 0) result supported)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.expected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.expected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.Misrouted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.Misrouted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.misroutedDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.misroutedDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.expectedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.expectedAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.windowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.windowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.windowed_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.windowed_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.template_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.template_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.program_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingKey.program_key
