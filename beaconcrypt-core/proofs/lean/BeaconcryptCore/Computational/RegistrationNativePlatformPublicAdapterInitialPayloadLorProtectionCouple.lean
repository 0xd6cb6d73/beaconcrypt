-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
/-! Coupling of the recorded flagged tracked run with the recorded protection-trace run.

Two recorded runs of the same initial-payload client are compared through one common run. The protection trace (R1) records the native hidden callback `LorProtectionTraceHiddenClosedSource.nativeTyped` under the FullCompiler handler; the recorded flagged tracked run of `LorProtectionTop.top` records the flagged tracked callbacks. Both are mapped onto the recorded run of the warm native dictionary `WarmFrontendQueries.native` (`LorJoinOther.native`), with every recorded before/after state mapped by the same state map (`logMap`).

- `history_project` and `full_project`: a per-callback state projection of typed callbacks lifts through the FullCompiler handler and through the recording handler (generic, no source term).
- `typed_tracked`: the R1 native hidden typed callback is the literal selective-entropy callback under the guarded World (`LorJoinOther.tracked`), up to reassociating its state; it is R1's `AfterExecution.backend` and the state-flattening law at one query. With `LorJoin.query_join` this gives `typed_project`: the R1 callback followed by `pi false` after reassociation is the warm native callback.
- `flag_project`: the flagged tracked callback with the tracker and flag dropped is the warm native callback (`LorProtectionFlag.typed_erases` and `LorTrackedFrontend.typed_erases`).
- `top_project` and `unmarked_source`: the recorded flagged tracked run of a marked client, with ghosts dropped from every recorded state, is the recorded warm native run of the marker-erased (native) client.
- `trace_project`: the recorded R1 run of any native client, with states mapped, is the recorded warm native run.

All statements are exact equalities on the literal source handlers; there is no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec Checks)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost FlagState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop (TopState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step)

section Generic

/-- Map the states of one recorded call. -/
def stepMap {S T : Type} (project : S → T) (step : Step S) : Step T := ⟨step.query, step.reply, project step.before, project step.after⟩

/-- Map a state and its call record. -/
def logMap {S T : Type} (project : S → T) (state : S × List (Step S)) : T × List (Step T) :=
  (project state.1, state.2.map (stepMap project))

/-- A per-callback state projection lifts through the recording handler for every program. -/
theorem history_project {S T X : Type} (first : QueryImpl RegistrationNativeInterface.FullSpec (StateT S ProbComp))
    (second : QueryImpl RegistrationNativeInterface.FullSpec (StateT T ProbComp)) (project : S → T)
    (step : ∀ query before, Prod.map id project <$> (first query).run before = (second query).run (project before))
    (work : OracleComp RegistrationNativeInterface.FullSpec X) (before : S × List (Step S)) :
    Prod.map id (logMap project) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler first) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler second) work).run
        (logMap project before) := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ (logMap project) (fun query current => ?_) work before
  have called := step query current.1
  dsimp only [StateT.run] at called
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler, StateT.run, logMap]
  rw [← called]
  simp only [Functor.map_map, Prod.map, id_eq, logMap, List.map_append, List.map_cons, List.map_nil, stepMap]

/-- A per-callback state projection of typed callbacks lifts through the FullCompiler handler. -/
theorem full_project {S T : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (first : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S ProbComp))
    (second : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT T ProbComp)) (project : S → T)
    (step : ∀ query before, Prod.map id project <$> (first query).run before = (second query).run (project before))
    (query : RegistrationNativeInterface.FullSpec.Domain) (before : RegistrationNativeLedger.State × S) :
    Prod.map id (Prod.map id project) <$> (RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds first query).run before =
      (RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds second query).run (before.1, project before.2) := by
  have unfold : ∀ {U : Type} (typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT U ProbComp))
      (current : RegistrationNativeLedger.State × U),
      (RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds typed query).run current =
        (((typed ∘ₛ RegistrationNativeRawAdapter.adapter wire).mapStateTBase
          (RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds)).flattenStateT query).run
          (current.1, current.2) := fun _ _ => rfl
  rw [unfold, unfold, QueryImpl.flattenStateT_mapStateTBase_apply_run, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  have inner := map_run_simulateQ_eq_of_query_map_eq (first ∘ₛ RegistrationNativeRawAdapter.adapter wire)
    (second ∘ₛ RegistrationNativeRawAdapter.adapter wire) project (fun adapted current => by
      simp only [QueryImpl.apply_compose]
      exact map_run_simulateQ_eq_of_query_map_eq first second project step _ current)
    ((RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds query).run before.1) before.2
  rw [← inner]
  simp only [Functor.map_map]
  rfl

end Generic

/-- Closing a two-layer state handler stack by an outer state handler is the flattened three-layer handler, up to reassociation of states (as in `LorProtectionTraceAfterExecution`). -/
private theorem nested {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {m : Type → Type} [Monad m] [LawfulMonad m] {S₁ S₂ W α : Type}
    (outer : QueryImpl spec₂ (StateT W m)) (inner : QueryImpl spec₁ (StateT S₂ (OracleComp spec₂)))
    (control : QueryImpl spec₀ (StateT S₁ (OracleComp spec₁))) (work : OracleComp spec₀ α)
    (first : S₁) (second : S₂) (world : W) :
    (simulateQ outer ((simulateQ (inner.mapStateTBase control).flattenStateT work).run (first, second))).run world =
    (fun result : α × (S₁ × (S₂ × W)) => ((result.1, (result.2.1, result.2.2.1)), result.2.2.2)) <$>
      (simulateQ ((outer.mapStateTBase inner).flattenStateT.mapStateTBase control).flattenStateT work).run
        (first, (second, world)) := by
  have h1 := simulateQ_mapStateTBase_run_eq_map_flattenStateT inner control work first second
  have back : (simulateQ (inner.mapStateTBase control).flattenStateT work).run (first, second) =
      (fun z : (α × S₁) × S₂ => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ inner ((simulateQ control work).run first)).run second := by
    rw [h1, Functor.map_map]
    simp
  have h2 := simulateQ_mapStateTBase_run_eq_map_flattenStateT outer inner ((simulateQ control work).run first) second world
  have h3 := simulateQ_mapStateTBase_run_eq_map_flattenStateT (outer.mapStateTBase inner).flattenStateT control work first
    (second, world)
  rw [back, simulateQ_map, StateT.run_map, h2, h3]
  simp only [Functor.map_map]

section Trace
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

local notation "provider" => RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate
local notation "nativeTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped (n := n)
  setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential)
  selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper
  writer candidate seed scalar route selected pairs publicKey challenge

/-- Reassociate the R1 native state into the selective-entropy state of `LorJoinOther.tracked`. -/
def reassociate {X Y Z : Type} (state : X × (Y × Z)) : (X × Y) × Z := ((state.1, state.2.1), state.2.2)

/-- The R1 native hidden typed callback is the literal selective-entropy callback under the guarded World, up to reassociating states. -/
theorem typed_tracked (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n)) :
    Prod.map id reassociate <$> (nativeTyped query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked setup checks wire route source credential seed scalar candidate
        provider selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        query).run (reassociate before) := by
  have flat := nested (CborRecordWorldSimulation.guarded setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route)
    (RegistrationNativePlatformSelectiveEntropyBackend.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider)
    (RegistrationNativePlatformPublicFrontend.handler setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
      (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
    (liftM (RegistrationNativeRawAdapter.TypedSpec.query query)) before.1 before.2.1 before.2.2
  rw [simulateQ_spec_query, simulateQ_spec_query] at flat
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.backend]
  have tracked : (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked setup checks wire route source credential seed scalar
      candidate provider selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      query).run (reassociate before) =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ (CborRecordWorldSimulation.guarded setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route)
        ((RegistrationNativePlatformSelectiveEntropyExecution.handler setup checks wire source credential seed scalar candidate provider
          selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
          (before.1, before.2.1))).run before.2.2 := rfl
  rw [tracked]
  unfold RegistrationNativePlatformSelectiveEntropyExecution.handler
  rw [flat]
  simp only [Functor.map_map]
  rfl

/-- The R1 native hidden typed callback followed by reassociation and the join map `pi false` is the warm native callback. -/
theorem typed_project (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n)) :
    Prod.map id (fun state => RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false (reassociate state)) <$>
      (nativeTyped query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native setup checks wire route source credential seed scalar candidate
        provider key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        query).run (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false (reassociate before)) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.query_join setup checks wire route source credential seed scalar candidate
    provider key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query false
    (reassociate before), ← typed_tracked, Functor.map_map]
  rfl

/-- The recorded R1 run of every native full-interface program, with every recorded state reassociated and mapped by `pi false`, is the recorded warm native run. -/
theorem trace_project (crypto : Pqxdh.Crypto) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) {X : Type}
    (work : OracleComp RegistrationNativeInterface.FullSpec X)
    (before : (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicFrontend.State source Platform ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n))) ×
      List (Step (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicFrontend.State source Platform ×
        (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n))))) :
    Prod.map id (logMap (Prod.map id (fun state => RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false (reassociate state)))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
        (RegistrationNativeFullCompiler.handler crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds
          nativeTyped)) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
        (RegistrationNativeFullCompiler.handler crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native setup checks wire route source credential seed scalar candidate
            provider key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)))
        work).run (logMap (Prod.map id (fun state => RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false (reassociate state))) before) :=
  history_project _ _ _ (full_project crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds _ _ _
    (typed_project setup checks wire route source credential seed scalar candidate key selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge)) work before

end Trace

section Flagged
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxRomAuth.CtxKey)
    (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (crypto : Pqxdh.Crypto) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

local notation "warm" => RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native (n := n) setup codec route wire sign seed
  scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer
local notation "flagged" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed (n := n) setup codec route wire sign seed
  scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer

/-- The flagged tracked typed callback with tracker and flag dropped is the warm native typed callback (for any CTX key). -/
theorem flag_project (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : FlagState n KemSK ProviderState P mldsa) :
    Prod.map id Prod.fst <$> (flagged query).run before = (warm query).run before.1 := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed_erases setup codec route wire sign seed scalar candidate
    provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer key query (before.1, before.2.1),
    ← RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_erases setup codec route wire sign seed scalar candidate
    provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer query before, Functor.map_map]
  rfl

/-- The recorded warm native handler of marker-erased clients. -/
noncomputable def unmarked : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
    (StateT ((RegistrationNativeLedger.State × RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) ×
      List (Step (RegistrationNativeLedger.State ×
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa))) ProbComp) :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
    (RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds warm) ∘ₛ RegistrationNativeInterface.observeFull) ∘ₛ
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget

/-- The recorded flagged tracked run of every marked client, with tracker and flag dropped from every recorded state, is the recorded warm native run. -/
theorem top_project {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec X)
    (before : TopState n KemSK ProviderState P mldsa × List (Step (TopState n KemSK ProviderState P mldsa))) :
    Prod.map id (logMap (Prod.map id Prod.fst)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top setup codec route wire sign seed scalar candidate
        provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer crypto serverKeyId bounds) work).run before =
      (simulateQ (unmarked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds) work).run
        (logMap (Prod.map id Prod.fst) before) := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ (logMap (Prod.map id Prod.fst)) (fun query current => ?_) work before
  cases query with
  | inl native =>
    have target : (unmarked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds (.inl native)) =
        simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
          (RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds warm)) (RegistrationNativeInterface.observeFull native) := by
      simp only [unmarked, QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget, simulateQ_spec_query]
    rw [target]
    exact history_project _ _ (Prod.map id Prod.fst)
      (full_project crypto wire serverKeyId bounds flagged warm Prod.fst
        (flag_project setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer))
      (RegistrationNativeInterface.observeFull native) current
  | inr marker =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top, unmarked, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forget, simulateQ_pure, StateT.run, map_pure]
    rfl

/-- The recorded warm native run of a compiled marked client is the recorded warm native run of the compiled native client. -/
theorem unmarked_source {A : Type} (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : (RegistrationNativeLedger.State × RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) ×
      List (Step (RegistrationNativeLedger.State ×
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa))) :
    (simulateQ (unmarked setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work {})).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
        (RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds warm))
        (RegistrationNativeInterface.asModeO .P (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work {}))).run
        before := by
  rw [unmarked, QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile_erases,
    QueryImpl.simulateQ_compose]
  rfl

end Flagged

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.stepMap' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.stepMap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.history_project' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.history_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.full_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.full_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.reassociate' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.reassociate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.typed_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.typed_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.typed_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.typed_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.trace_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.trace_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.flag_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.flag_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.unmarked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.unmarked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.top_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.top_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.unmarked_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.unmarked_source
