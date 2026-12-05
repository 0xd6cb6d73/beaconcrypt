-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource
/-! The literal saved frontend closure is connected to the complete-history Stage source interpreter. No opaque KEM/provider state is read by Stage work, and all original World and CTX effects remain in order on the same component. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeHiddenInterpreter (Provider)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

noncomputable def stage : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
      (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .inl query => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run before.2
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx query

/-- Literal frontend Stage embedding is the exact saved executable World/CTX closure, including its complete material-free backend state. -/
theorem query (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (request : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage request) =
      stage (KemSK := KemSK) (ProviderState := ProviderState) request := by
  cases request with
  | inl effect =>
    funext before
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, PqxdhRecordLiftInterface.effectLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world,
      RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork,
      QueryImpl.flattenStateT, StateT.run, StateT.mk, lift_apply, simulateQ_spec_query,
      Functor.map_map, stage]
    rfl
  | inr request =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.ctx, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, stage]

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)

/-- The literal Stage embedding preserves every adaptive continuation before interpreting the selected component. -/
theorem program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work) =
      simulateQ (stage (KemSK := KemSK) (ProviderState := ProviderState)) work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext request
  exact query setup codec route wire sign seed scalar candidate provider nonces request

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

/-- Every actual saved closure Stage leaf is the complete-history source implementation; the opaque backend remains unchanged. -/
theorem closed_query (decode : RawDecoder) (key : CtxKey)
    (request : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (component : SourceState) :
    (fun result => (result.1.1, (result.1.2.1, (result.1.2.2, result.2)))) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage request)).run before)).run component =
      (fun result => (result.1, (before.1, result.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.implementation decode setup.source.crypto key request).run (before.2, component) := by
  rw [query setup codec route wire sign seed scalar candidate provider nonces]
  cases request with
  | inl effect =>
    simp only [stage, RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.effect, StateT.run,
      simulateQ_map, map_apply, Functor.map_map, Prod.map_def, id_eq]
  | inr request =>
    simp only [stage, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.ctx,
      StateT.run, bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply,
      Functor.map_map, Prod.map_def, id_eq]

abbrev Full (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × SourceState
abbrev Combined (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState ×
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.State n

def pack (before : Full n KemSK ProviderState) : Combined n KemSK ProviderState :=
  (before.1.1, (before.1.2, before.2))

private noncomputable def compiled (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (Full n KemSK ProviderState) ProbComp) :=
  ((sourceImpl true decode crypto key).mapStateTBase (stage (KemSK := KemSK) (ProviderState := ProviderState))).flattenStateT

private noncomputable def lifted (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (Combined n KemSK ProviderState) ProbComp) :=
  fun request before => (fun result => (result.1, (before.1, result.2))) <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.implementation decode crypto key request).run before.2

private theorem lift_program (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : Combined n KemSK ProviderState) :
    (simulateQ (lifted decode crypto key) work).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.implementation decode crypto key) work).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind request next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run, bind_apply, lifted,
      map_bind, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (before.1, result.2)

/-- The complete actual saved closure executes every adaptive Stage continuation on the same full component, preserving the opaque backend and exact World/CTX effects. -/
theorem closed_program (decode : RawDecoder) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (component : SourceState) :
    (fun result => (result.1.1, (result.1.2.1, (result.1.2.2, result.2)))) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before)).run component =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.implementation decode setup.source.crypto key) work).run
          (before.2, component) := by
  rw [program setup codec route wire sign seed scalar candidate provider nonces]
  have leaf : ∀ request state,
      Prod.map id pack <$>
        (compiled (n := n) (KemSK := KemSK) (ProviderState := ProviderState) decode setup.source.crypto key request).run state =
        (lifted decode setup.source.crypto key request).run (pack state) := by
    intro request state
    have actual := closed_query setup codec route wire sign seed scalar candidate provider nonces decode key request state.1 state.2
    rw [query setup codec route wire sign seed scalar candidate provider nonces] at actual
    simpa only [compiled, lifted, pack, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      StateT.run, StateT.mk, Functor.map_map, Prod.map_def, id_eq] using actual
  have combined := map_run_simulateQ_eq_of_query_map_eq
    (compiled decode setup.source.crypto key) (lifted decode setup.source.crypto key) pack leaf work (before, component)
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (sourceImpl true decode setup.source.crypto key) (stage (KemSK := KemSK) (ProviderState := ProviderState)) work before component
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2.1, (result.1.2.2, result.2))))) natural
  simp only [Functor.map_map, pack] at combined observed
  exact observed.trans (combined.trans (lift_program decode setup.source.crypto key work (pack (before, component))))

/-- The exact saved executable closure reaches the original local Stage source while retaining every operational history field; only selected public-input instrumentation is normalized on both poststates. -/
theorem normalized_program (decode : RawDecoder) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (component : SourceState) :
    (fun result => (result.1.1, (result.1.2.1,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase (result.1.2.2, result.2)))) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before)).run component =
      (fun result => (result.1, (before.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode setup.source.crypto key) work).run
          (before.2, component) := by
  have actual := congrArg (Functor.map (fun result => (result.1,
    (result.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase result.2.2))))
    (closed_program setup codec route wire sign seed scalar candidate provider nonces decode key work before component)
  have joined := congrArg (Functor.map (fun result => (result.1, (before.1, result.2))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.program_source decode setup.source.crypto key work (before.2, component))
  simp only [Functor.map_map, Prod.map, id_eq] at actual joined
  exact actual.trans joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.closed_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.closed_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.closed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.closed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.normalized_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.normalized_program
