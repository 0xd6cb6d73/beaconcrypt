-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClientView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReadStop
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionDecision
/-! The live forward-secrecy client at the adversary boundary, part 2: reads, every adversary query, the client opacity layer and the decision projection.

The adversary interface of the record game is `LiveDisclosureRootRecordModel.Spec .P` (public ledger commands and live reads). `ledgerG` is the Root-generic client of that interface over the view interface of `RegistrationNativePlatformPublicAdapterLiveFsHandleClientView`. The module proves, for every adversary query and with no premise beyond the source objects:

* `read_source`, `ledger_low_source`, `ledger_source` (world-free source equations): the literal template client `clientLedger` (the literal ledger handler over `clientLow`, and `clientRead`) is the byte instance of `ledgerG` lowered through `lower`, up to the state projection `proj1`; `literal_stack` lifts this to the literal stack over any inner service.
* `read_natural`, `ledger_natural`: the handle instance (`Root := CellService.Handle`) realizes to the byte instance by `tau f` for every realization `f`, with no cell query and no hidden byte. This is the `natural` premise of `LiveFsOpacityLayer.Layer.stacked`, so `clientLayer` is the opacity layer of the whole client, given only the per-query laws `presH`, `presB`, `word` of the Word service below it, which stay parameters (they are proved by later work, never assumed by an endpoint).
* `read_stopped_flag`, `read_value_history`, `read_zero`, `read_protected`: a read the service answers as stopped raises the sticky flag, an answered read is recorded in the history, and the LIB emitter answers a lineage read by the literal byte read at stop 0 and by a stop at a protected position.
* `decision_source`: the original client decision `clientDecision` (session record on the client witness and the sticky flag) factors through `proj1`, as the decision `decisionG` on the projected state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret History RecordOwner tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots last toObs)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot sourceSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster roster)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (clientKernel)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots RootInfo lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-! ### Reads -/

private theorem read_step (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (request : Request) (before : ClientState n source KemSK) (opening : RegistrationNativeKemServerState.State n source) :
    Prod.map id proj1 <$> (if policy before.ledger.ledger.transcript opening request then
        (pure (none, { before with flag := true }) : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) _)
      else do
        let reply ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer created credential refused request opening
        pure (reply, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead request reply before)) =
      simulateQ (lower created credential policy) (readK refused request (proj1 before)
        (readOf created credential policy before.ledger.ledger.transcript request opening)) := by
  by_cases stop : policy before.ledger.ledger.transcript opening request
  · simp only [stop, ↓reduceIte, readOf, readK, simulateQ_pure, map_pure]
    rfl
  · simp only [stop, ↓reduceIte, readOf, Bool.false_eq_true]
    cases request
    case beacon index field =>
      cases field
      case kem =>
        simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, readK, kemOf]
        cases found : opening.beacons[index]? with
        | none => simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
        | some owner =>
          by_cases live : RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner
          · by_cases same : refused = some owner.kemHandle
            · simp [live, same, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
                RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
            · simp [live, same, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
                RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1, lower]
          · simp [live, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
      all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, readK,
        RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
    all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, readK,
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]

/-- T1 + T2a for every live read, including policy stops and KEM pool reveals. -/
theorem read_source (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (request : Request) (before : ClientState n source KemSK) :
    Prod.map id proj1 <$> (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential policy
        refused request).run before =
      simulateQ (lower created credential policy) ((readG (ObsT := Obs) refused request).run (proj1 before)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead, readG, StateT.run, simulateQ_bind,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, map_bind, lower, bind_map_left]
  congr 1
  funext opening
  exact read_step created credential policy refused request before opening

/-- T2b for every live read: reads carry no root value, so the handle instance realizes trivially. -/
theorem read_natural (f : Handle → RatchetChain) (refused : Option Nat) (request : Request) (s : StateG Handle source KemSK) :
    simulateQ (tau f) ((readG (ObsT := Obs) refused request).run (projC f s)) =
      Prod.map id (projC f) <$> (readG (ObsT := List (Option Handle)) refused request).run s := by
  simp only [readG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    map_bind, tau]
  congr 1
  funext decided
  cases decided with
  | policy => simp [readK, projC]
  | stopped => simp [readK, projC]
  | value reply => simp [readK, projC]
  | kem handle =>
    cases handle with
    | none => simp [readK, projC]
    | some handle =>
      by_cases same : refused = some handle
      · simp [readK, projC, same]
      · simp [readK, projC, same, tau]

/-- Protected-read stop, client half of `zeroS`: a read the Word service answers `stopped` raises the sticky flag and records nothing. -/
theorem read_stopped_flag {Root ObsT κ : Type} {C : OracleSpec κ}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (OracleComp C)) (refused : Option Nat) (request : Request)
    (s : StateG Root source KemSK) (stopped : word (.read s.ledger.ledger.transcript request) = pure .stopped) :
    simulateQ word ((readG refused request).run s) = pure (none, { s with flag := true }) := by
  simp only [readG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  change word (.read s.ledger.ledger.transcript request) >>= _ = _
  rw [stopped, pure_bind]
  simp [readK]

/-- Protected-read stop, client half of `zero₀`: an answered read is recorded in the history (the candidate source of the gate). -/
theorem read_value_history {Root ObsT κ : Type} {C : OracleSpec κ}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (OracleComp C)) (refused : Option Nat) (request : Request)
    (s : StateG Root source KemSK) (reply : Option (Secret source KemSK))
    (answered : word (.read s.ledger.ledger.transcript request) = pure (.value reply)) :
    simulateQ word ((readG refused request).run s) =
      pure (reply, { s with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply s.history }) := by
  simp only [readG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  change word (.read s.ledger.ledger.transcript request) >>= _ = _
  rw [answered, pure_bind]
  simp [readK]

/-- The LIB read emitter as a read decision: a stopped emission is a cell stop. -/
def toReply : Option (Option (Secret source KemSK)) → ReadReply source KemSK
  | none => .stopped
  | some reply => .value reply

open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads (kernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads (emit reply)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (native)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (nativeKernel)

/-- World zero (stop 0): a live lineage read through the handle World returns the literal byte read (LIB `read_production`). -/
theorem read_zero (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (start : PqxdhSecretInputKdf.RootOutput)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.World n) (owner : RecordOwner)
    (kind : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.Kind) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl crypto start [] 0)
      (toReply <$> emit (source := source) (KemSK := KemSK) (reply kind (kernel frontend before owner))) =
      pure (.value (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.request owner kind)
        (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
          { backend with world := native (nativeKernel crypto start []) before }))) := by
  rw [simulateQ_map, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldReads.read_production created credential
    privateRoots scalar frontend backend crypto start before owner kind, map_pure]
  rfl

/-- A protected position (below the stop) is a cell stop, so the client raises its flag (`read_stopped_flag`). -/
theorem read_protected (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (start : PqxdhSecretInputKdf.RootOutput)
    (cells : List PqxdhFullSecretInputKdf.FullOutput) (stop index : Nat) (hidden : index < stop) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl crypto start cells stop)
      (toReply <$> emit (source := source) (KemSK := KemSK) (some (.chain (.lineage index)))) = pure .stopped := by
  rw [simulateQ_map, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReads.emit_stopped crypto start cells stop index hidden,
    map_pure]
  rfl

/-! ### The literal ledger branch of a public command -/

noncomputable def scopeG {Root : Type} (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (before : StateG Root source KemSK) : Option Scope :=
  match query with
  | .inr (.test handle left right) =>
      some ⟨handle, left, right, before.ledger.transcript.length + before.history.observations.length⟩
  | _ => none

noncomputable def ledgerLowG {Root ObsT : Type} (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) :
    StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
      ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query) :=
  fun before => do
    let result ← ((QueryImpl.mapStateTBase (lowG lastOf (scopeG query before))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run before.ledger).run before
    pure (result.1.1, { result.2 with ledger := result.1.2 })

/-- T1 + T2a for every public command of the adversary interface: the literal ledger branch of `clientLedger` is the lowered generic byte client, lifted through the literal ledger handler (whatever low callbacks it issues). -/
theorem ledger_low_source (crypto : Pqxdh.Crypto) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain) (before : ClientState n source KemSK) :
    Prod.map id proj1 <$> (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential
        policy refused serverKid bounds (.inl query)).run before =
      simulateQ (lower created credential policy) ((ledgerLowG lastFixed crypto serverKid bounds query).run (proj1 before)) := by
  have lift := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query before))
    ((lower created credential policy).mapStateTBase
      (lowG lastFixed (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query before))) proj1
    (fun t s => low_source created credential policy _ t s)
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run before.ledger) before
  rw [← QueryImpl.simulateQ_mapStateTBase_run] at lift
  show Prod.map id proj1 <$> ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query before))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run before.ledger)).run before >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 })) =
    simulateQ (lower created credential policy) ((simulateQ (lowG lastFixed (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query before))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run before.ledger)).run (proj1 before) >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }))
  rw [simulateQ_bind, ← lift, map_bind, bind_map_left]
  simp only [simulateQ_pure, map_pure]
  rfl

/-! ### Whole client layer at the adversary boundary -/

noncomputable def ledgerG {Root ObsT : Type} (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK)))
  | .inl query => ledgerLowG lastOf crypto serverKid bounds query
  | .inr request => readG refused request

/-- T1 + T2a for every adversary query (world-free source equation). -/
theorem ledger_source (crypto : Pqxdh.Crypto) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (t : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : ClientState n source KemSK) :
    Prod.map id proj1 <$> (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential
        policy refused serverKid bounds t).run before =
      simulateQ (lower created credential policy) ((ledgerG lastFixed crypto serverKid bounds refused t).run (proj1 before)) := by
  cases t with
  | inl query => exact ledger_low_source crypto created credential policy refused serverKid bounds query before
  | inr request => exact read_source created credential policy refused request before

/-- T2b for every adversary query: the handle client realizes to the byte client (the `natural` premise). -/
theorem ledger_natural (f : Handle → RatchetChain) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (t : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (s : StateG Handle source KemSK) :
    simulateQ (tau f) ((ledgerG lastFixed crypto serverKid bounds refused t).run (projC f s)) =
      Prod.map id (projC f) <$> (ledgerG last crypto serverKid bounds refused t).run s := by
  cases t with
  | inr request => exact read_natural f refused request s
  | inl query =>
    have lift := OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (lowG (source := source) (KemSK := KemSK) last (scopeG query s))
      ((tau f).mapStateTBase (lowG lastFixed (scopeG query s))) (projC f)
      (fun t s => (low_natural f _ t s).symm)
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run s.ledger) s
    rw [← QueryImpl.simulateQ_mapStateTBase_run] at lift
    show simulateQ (tau f) ((simulateQ (lowG lastFixed (scopeG query s))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run s.ledger)).run (projC f s) >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 })) =
      Prod.map id (projC f) <$> ((simulateQ (lowG last (scopeG query s))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run s.ledger)).run s >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }))
    rw [simulateQ_bind, ← lift, map_bind, bind_map_left]
    simp only [simulateQ_pure, map_pure]
    rfl

/-- The opacity layer of the whole client at the adversary boundary, with the handle Word service `wordH` and its byte counterpart `wordB` as parameters. Their per-query laws `presH`, `presB`, `word` stay parameters of this definition (later work proves them per instance); the client law `natural` is discharged here by `ledger_natural`. -/
noncomputable def clientLayer {κ W σw σwH : Type} {C : OracleSpec κ} (cells : W → QueryImpl C ProbComp)
    (interp : W → Handle → RatchetChain) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (wordB : W → QueryImpl (VSpec RatchetChain Obs source KemSK) (StateT σw ProbComp))
    (wordH : QueryImpl (VSpec Handle (List (Option Handle)) source KemSK) (StateT σwH (OracleComp C)))
    (projW : W → σwH → σw) (invW : σwH → Prop)
    (presH : ∀ w q s, invW s → ∀ y ∈ support (simulateQ (cells w) ((wordH q).run s)), invW y.2)
    (presB : ∀ w q s, invW s → ∀ y ∈ support (simulateQ (cells w) ((simulateQ wordH (tau (interp w) q)).run s)), invW y.2)
    (word : ∀ w q s, invW s →
      Prod.map id (projW w) <$> simulateQ (cells w) ((simulateQ wordH (tau (interp w) q)).run s) = (wordB w q).run (projW w s)) :
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      C W (StateG Handle source KemSK × σwH) (StateG RatchetChain source KemSK × σw) cells
      (fun w => RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (ledgerG lastFixed crypto serverKid bounds refused) (wordB w)) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.stacked cells (ledgerG lastFixed crypto serverKid bounds refused) wordB
    (ledgerG last crypto serverKid bounds refused) wordH (fun w => tau (interp w)) (fun w => projC (interp w)) projW invW
    (fun w t s => ledger_natural (interp w) crypto serverKid bounds refused t s) presH presB word

/-- The literal byte stack (`clientLedger` over any inner service, for example the expansion service over a pinned root oracle) is, up to `proj1`, the generic byte stack whose Word service is the lowered inner service: the byte side of `clientLayer` with `wordB w q := simulateQ (inner w) (lower q)`. -/
theorem literal_stack (crypto : Pqxdh.Crypto) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) {τ : Type}
    (inner : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT τ ProbComp)) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (s : ClientState n source KemSK) (x : τ) :
    Prod.map id (Prod.map proj1 id) <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused
          serverKid bounds) inner) oa).run (s, x) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (ledgerG lastFixed crypto serverKid bounds refused)
        (fun q => simulateQ inner (lower created credential policy q))) oa).run (proj1 s, x) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_lower _ _ (lower created credential policy) proj1
    (fun t s => ledger_source crypto created credential policy refused serverKid bounds t s) inner oa s x

/-! ### The client decision factors through the projection -/

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (ClientSnapshot clientWitness)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (asView)

/-- The client witness on symbolic byte snapshots: the first snapshot, through its public view (LIB `asView`), as `clientWitness` uses the first source snapshot. -/
noncomputable def witnessG (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    {Value : Type} (value : Value × RegistrationNativeLedger.State) (snapshots : List (Snapshot RatchetChain))
    (_history : History source KemSK) : Option (RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget) :=
  snapshots.head?.bind fun snapshot =>
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness crypto budget id value
      (asView crypto.crypto value.2.ledger.transcript snapshot)

/-- The original session/eligibility/guess decision with the sticky stopped-read flag, on the projected client state. -/
noncomputable def decisionG {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State) (s : StateG RatchetChain source KemSK) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord (witnessG crypto budget) filter guess winning target
    value s.snapshots s.history && !s.flag

private theorem mapSnapshot_id' (snapshot : Snapshot RatchetChain) : mapSnapshot id snapshot = snapshot := by
  obtain ⟨scope, depth, origin, roster⟩ := snapshot
  cases origin <;> rfl

private theorem witness_list (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    {Value : Type} (value : Value × RegistrationNativeLedger.State) (snapshots : List (ClientSnapshot n source))
    (history : History source KemSK) :
    clientWitness crypto budget value snapshots history = witnessG crypto budget value (snapshots.map sourceSnapshot) history := by
  cases snapshots with
  | nil => rfl
  | cons snapshot rest =>
    have single := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.witness_source id crypto budget value
      (sourceSnapshot snapshot) snapshot history (mapSnapshot_id' _)
    simp only [witnessG, List.map_cons, List.head?_cons, Option.bind_some]
    rw [single]
    rfl

private theorem record_congr {Value Log₁ Log₂ : Type} {budget : PqxdhDeploymentInterface.Budget}
    (w₁ : RegistrationNativePlatformPublicAdapterLiveFsEvents.WitnessFn budget source KemSK Value Log₁)
    (w₂ : RegistrationNativePlatformPublicAdapterLiveFsEvents.WitnessFn budget source KemSK Value Log₂)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (value : Value × RegistrationNativeLedger.State)
    (log₁ : Log₁) (log₂ : Log₂) (history : History source KemSK) (same : w₁ value log₁ history = w₂ value log₂ history) :
    RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord w₁ filter guess winning target value log₁ history =
      RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord w₂ filter guess winning target value log₂ history := by
  cases winning
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt, Bool.false_eq_true, ↓reduceIte]
    rw [same]
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt, RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt,
      ↓reduceIte]
    rw [same]

/-- The original client decision (LIB `clientDecision`: session record on the client witness, and not the sticky flag) is the decision `decisionG` on the projected state `proj1`, for every client state. -/
theorem decision_source {Value σ : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) (z : Value × σ)
    (s : ClientState n source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision crypto budget filter guess target winning
        (z.1, s.ledger) s =
      decisionG crypto budget filter guess target winning (z.1, (proj1 s).ledger) (proj1 s) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision, decisionG]
  rw [record_congr (clientWitness crypto budget) (witnessG crypto budget) filter guess winning target (z.1, s.ledger)
    s.snapshots (s.snapshots.map sourceSnapshot) s.history (witness_list crypto budget (z.1, s.ledger) s.snapshots s.history)]
  rfl

#guard_full_output_values decision_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.witness_source]
#guard_full_output_values ledger_natural includes [low_natural, read_natural]
#guard_full_output_values literal_stack includes [ledger_source, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_lower]
#guard_full_output_values clientLayer includes [ledger_natural, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.stacked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_stopped_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_stopped_flag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_value_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_value_history
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.toReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.toReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_protected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerLowG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerLowG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_low_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.clientLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.clientLayer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.literal_stack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.literal_stack
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.witnessG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.witnessG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decisionG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decisionG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decision_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decision_source
