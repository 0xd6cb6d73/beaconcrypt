-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects
/-! The actual unfiltered source hidden-material Finish is joined to the selected ordinary CTX client through its complete owner installation/abort continuation. Native uniform/primitive counters and the preexisting fine record-request ledger are the named private projections; the actual effect ledger, source protocol state, cache, application result and owner phase are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete
open CtxRomAuth
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View project actualView world)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation ctx)
variable {n : Nat} {Auxiliary A : Type} {source : RegistrationNativeMldsa.Source}

private theorem environment_query (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (EnvEffects n).Domain) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query)).run before =
      (world query).run (project before) := by
  change Prod.map id project <$>
    (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects (.inl query))).run before = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.query_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.query_source
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key (.inl query) before

/-- All actual installer, abort and phase effects use the same original World, effect ledger and cache. -/
theorem environment_source (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work)).run before =
      (simulateQ world work).run (project before) := by
  rw [←QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ project (environment_query crypto key) work before

private noncomputable def admin (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) (StateT CtxRO.QueryCache ProbComp) := fun query cache =>
  (fun result => (result.1, result.2.2)) <$> (world (.inr query)).run (before, cache)

/-- The selected opening body is the actual source opening, with all arbitrary prior component histories retained privately. -/
theorem body_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (key : PqxdhSecretInputKdf.RootOutput)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) (before : State n) :
    (simulateQ world (RegistrationBeaconRecordSourceProgram.fromOutput crypto writer descriptor
      (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run (project before) =
    Prod.map id project <$>
      (simulateQ (ctx RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run before := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.program_nonseal
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key _ (by
      apply IsQueryBoundP.of_imp _ (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound descriptor nonce seed)
      intro query selected
      rcases query with ((coin | (hash | input)) | raw) | known
      · exact False.elim selected
      · exact False.elim selected
      · exact True.intro
      · exact False.elim selected
      · exact False.elim selected)]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.body_source crypto writer descriptor key nonce seed before

/-- The literal selected-key oracle embedding is the shared charged component interpreter. -/
theorem ctx_program (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) :
    simulateQ (implementation (n := n) RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx work) =
      simulateQ (ctx RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key) work := by
  rw [←QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    simulateQ_spec_query, implementation]

/-- Source installation, refusal and abort callbacks preserve the exact owner result and complete local environment beside the same World/cache view. -/
theorem installed_source (crypto : Pqxdh.Crypto) (key : CtxKey) (owner current : SelectedOwner source)
    (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (((RegistrationNativePlatformBeaconMaterialFrontend.installed RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment
          owner kernel opened).run current).run env)).run before =
      (simulateQ world
        (((RegistrationNativePlatformBeaconMaterialFrontend.installed
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner kernel opened).run current).run env)).run (project before) := by
  have actual := environment_source crypto key
    (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner kernel opened).run current).run env) before
  rw [RegistrationNativePlatformBeaconMaterialFrontend.installed_run] at actual
  exact actual

/-- The whole selected opening followed by literal source installation/abort agrees with the current source hidden-material continuation. -/
theorem normalized_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (slot : Slot n) (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (env : EnvState Auxiliary) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key) (do
        let opened ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client ready.descriptor nonce seed)
        ((RegistrationNativePlatformBeaconMaterialFrontend.installed RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment
          owner (fun _ => .hidden slot) opened).run current).run env)).run before =
      (simulateQ world (do
        let opened ← RegistrationBeaconRecordSourceProgram.fromOutput crypto writer ready.descriptor
          (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)
        ((RegistrationNativePlatformBeaconMaterialFrontend.installed
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner (fun _ => .hidden slot) opened).run current).run env)).run (project before) := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [ctx_program]
  have joined := congrArg (fun computation => computation >>= fun result =>
    (simulateQ world (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner (fun _ => .hidden slot) result.1).run current).run env)).run result.2)
    (body_source crypto writer ready.descriptor key nonce seed before)
  simp only [bind_map_left, Prod.map_def, id_eq] at joined
  trans (do
    let result ← (simulateQ (ctx RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client ready.descriptor nonce seed)).run before
    (simulateQ world (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner (fun _ => .hidden slot) result.1).run current).run env)).run (project result.2))
  · apply bind_congr
    rintro ⟨opened, after⟩
    exact installed_source crypto.crypto key owner current (fun _ => .hidden slot) opened env after
  · exact joined.symm

abbrev LocalResult (source : RegistrationNativeMldsa.Source) (Auxiliary : Type) :=
  (RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState Auxiliary

def localView (result : LocalResult source Auxiliary) : LocalResult source Auxiliary :=
  (result.1, RegistrationBeaconReferenceNativeRecord.erase result.2)

/-- The actual complete selected hidden Finish source, including both installer outcomes and all owner transitions, is the charged key-free source-stage compiler. Only named private instrumentation is projected. -/
theorem selected_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (key : PqxdhSecretInputKdf.RootOutput) (env : EnvState Auxiliary)
    (before : PqxdhRecordLiftWorld.State n) (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (Prod.map localView project) <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env)).run
          (erase before, { component with cache := before.primitive.2 }) =
    (Prod.map localView actualView) <$>
      (simulateQ PqxdhRecordLiftWorld.effects
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
          (.hidden ⟨reference.slot, (key, reference.nonce)⟩)).run current).run env)).run before := by
  let compiledBefore : State n := (erase before, { component with cache := before.primitive.2 })
  have native0 := congrArg (Functor.map (Prod.map localView id))
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_program_actual
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key
      (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
        (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
        (.hidden ⟨reference.slot, (key, reference.nonce)⟩)).run current).run env) before component)
  have native1 := congrArg (fun program => (simulateQ world program).run (actualView before))
    (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.chosen_erased crypto writer
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner current ready reference.slot (key, reference.nonce) env)
  have compiled0 := congrArg (fun program => Prod.map id project <$>
    (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key) program).run compiledBefore)
    (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.selected_erased owner current ready reference env)
  simp only [simulateQ_ofLift_eq_self, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq, localView] at native0 native1 compiled0 ⊢
  exact compiled0.trans ((normalized_source crypto writer owner current ready reference.slot key reference.nonce
    RegistrationBeaconSeed.fixedSeed (RegistrationBeaconReferenceNativeRecord.erase env) compiledBefore).trans
      (native0.trans native1).symm)

/-- Known-key and nonselected hidden choices retain the literal full source opening and original environment program. -/
theorem chosen_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePairedChoice.Choice n) (key : CtxKey) (env : EnvState Auxiliary)
    (before : PqxdhRecordLiftWorld.State n) (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (Prod.map localView project) <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
          RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner ready choice).run current).run env)).run
          (erase before, { component with cache := before.primitive.2 }) =
    (Prod.map localView actualView) <$>
      (simulateQ PqxdhRecordLiftWorld.effects
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready choice).run current).run env)).run before := by
  let work := (((RegistrationNativePlatformBeaconMaterialFrontend.program crypto writer owner ready choice).run current).run env)
  have compiled := environment_source crypto.crypto key work (erase before, { component with cache := before.primitive.2 })
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_program_actual
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key work before component
  have same := compiled.trans native.symm
  have observed := congrArg (Functor.map (Prod.map localView id)) same
  simpa only [StateT.run, RegistrationNativePlatformBeaconMaterialFrontend.chosen, simulateQ_ofLift_eq_self,
    Functor.map_map, Prod.map_def, id_eq, work] using observed

/-- Private source reconstruction restores only the selected cell held by the component interpreter. It is not an executable client input or network reply. -/
def restoreChoice (key : CtxKey) (selectedSlot : Nat) (knownKeys : Nat → CtxKey) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n → RegistrationNativePairedChoice.Choice n
  | .known output => .known output
  | .hidden reference => .hidden ⟨reference.slot,
      ((if reference.slot.val = selectedSlot then key else knownKeys reference.slot.val), reference.nonce)⟩

/-- All material branches use the complete source Finish, and the selected branch obtains its key only from the ordinary component interpreter. -/
theorem branch_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n)
    (key : CtxKey) (env : EnvState Auxiliary)
    (before : PqxdhRecordLiftWorld.State n) (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (Prod.map localView project) <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env)).run
          (erase before, { component with cache := before.primitive.2 }) =
    (Prod.map localView actualView) <$>
      (simulateQ PqxdhRecordLiftWorld.effects
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
            (restoreChoice key selectedSlot knownKeys choice)).run current).run env)).run before := by
  cases choice with
  | known output => exact chosen_source crypto writer owner current ready (.known output) key env before component
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_left same,
        restoreChoice]
      exact selected_source crypto writer owner current ready reference key env before component
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right same,
        restoreChoice, RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
      exact chosen_source crypto writer owner current ready
        (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩) key env before component

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.environment_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.body_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.installed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.installed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.normalized_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.normalized_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.chosen_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.chosen_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.branch_source
