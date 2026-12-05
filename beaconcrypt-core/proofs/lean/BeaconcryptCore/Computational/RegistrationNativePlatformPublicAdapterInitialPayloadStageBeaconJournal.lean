-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal
/-! Full operational source journal through actual Beacon installation, refusal and abort. Native environment state and owner phases are retained, with only selected public-input instrumentation normalized. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State ctx implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
variable {n : Nat} {Auxiliary A : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def environment : QueryImpl (EnvEffects n) (StateT (State n) ProbComp) :=
  fun query => RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.source (.inl query)

/-- Every literal native Beacon installer/abort effect retains full operational history, actual World charge and cache, normalizing only public-input instrumentation. -/
theorem environment_source (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work)).run before =
      (simulateQ environment work).run (erase before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ erase
    (fun query prior => RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.query_source
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key (.inl query) prior) work before

/-- Actual owner installation/refusal/abort keeps the exact native local environment and owner state beside the complete source journal. -/
theorem installed_source (crypto : Pqxdh.Crypto) (key : CtxKey) (owner current : SelectedOwner source)
    (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
        (((RegistrationNativePlatformBeaconMaterialFrontend.installed RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment
          owner kernel opened).run current).run env)).run before =
      (((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner kernel opened).run current).run env).run (erase before) := by
  have actual := environment_source crypto key
    (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner kernel opened).run current).run env) before
  rw [RegistrationNativePlatformBeaconMaterialFrontend.installed_run,
    RegistrationNativePlatformBeaconMaterialFrontend.installed_run] at actual
  exact actual


private theorem ctx_program (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) :
    simulateQ (implementation (n := n) RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx work) =
      simulateQ (ctx RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    simulateQ_spec_query, implementation]

private theorem normalized_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (slot : Slot n) (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
    (env : EnvState Auxiliary) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key) (do
        let opened ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client ready.descriptor nonce seed)
        ((RegistrationNativePlatformBeaconMaterialFrontend.installed RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment
          owner (fun _ => .hidden slot) opened).run current).run env)).run before =
      (do let opened ← (RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.finish crypto ready.descriptor key nonce seed).run before
          (((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden slot) opened.1).run current).run env).run
            (erase opened.2)) := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [ctx_program, RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.client_source]
  apply bind_congr
  intro result
  exact installed_source crypto.crypto key owner current (fun _ => .hidden slot) result.1 env result.2

noncomputable def selected (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (reference : Reference n) (key : CtxKey) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (StateT (State n) ProbComp) (RustM (Option Pqxdh.Bytes)) := do
  let _ ← StateT.lift (RegistrationBeaconMaterialRead.charge .initialKdf)
  let _ ← if RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
    then StateT.lift (RegistrationBeaconMaterialRead.charge .ratchetKdf) else pure ()
  let opened ← StateT.lift (StateT.lift
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.finish crypto ready.descriptor key reference.nonce RegistrationBeaconSeed.fixedSeed))
  let _ ← StateT.lift (StateT.lift (modify erase))
  RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden reference.slot) opened

/-- Complete initial source opening followed by the actual owner installer/abort retains all native local state and operational history, even when the original opening or installer fails. -/
theorem selected_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : Reference n) (key : CtxKey) (env : EnvState Auxiliary) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env)).run before =
      (((selected crypto owner ready reference key).run current).run env).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected selected
  by_cases valid : RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
  all_goals
    simp only [valid, ite_true, ite_false, StateT.run_bind, StateT.run_lift,
      RegistrationBeaconMaterialRead.charge, StateT.run_modify, pure_bind, simulateQ_bind,
      bind_pure_comp, bind_map_left]
    have actual := normalized_source crypto owner current ready reference.slot key reference.nonce RegistrationBeaconSeed.fixedSeed
      { env with recordRequests := env.recordRequests ++ [.initialKdf] ++
        (if RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
          (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
          then [.ratchetKdf] else []) } before
    simpa only [simulateQ_bind, StateT.run_bind, valid, ite_true, ite_false, List.append_nil] using actual


/-- Known and other-hidden source choices run the literal native material program with full operational history and original owner/environment state. -/
theorem chosen_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePairedChoice.Choice n) (key : CtxKey) (env : EnvState Auxiliary) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
          RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner ready choice).run current).run env)).run before =
      (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready choice).run current).run env).run (erase before) := by
  have actual := environment_source crypto.crypto key
    (((RegistrationNativePlatformBeaconMaterialFrontend.program crypto writer owner ready choice).run current).run env) before
  simpa only [RegistrationNativePlatformBeaconMaterialFrontend.chosen, StateT.run] using actual

noncomputable def branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (key : CtxKey) (owner : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (choice : Choice n) :
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary (StateT (State n) ProbComp) (RustM (Option Pqxdh.Bytes)) :=
  fun current env before => match choice with
  | .known output => (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready (.known output)).run current).run env).run (erase before)
  | .hidden reference => if reference.slot.val = selectedSlot then (((selected crypto owner ready reference key).run current).run env).run before
      else (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready
        (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩)).run current).run env).run (erase before)

/-- Every actual material branch has the same full-history source execution, including known choices, malformed source descriptors, failed openings, refused installers and owner aborts. -/
theorem branch_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (key : CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (choice : Choice n) (env : EnvState Auxiliary) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env)).run before =
      (((branch crypto writer selectedSlot knownKeys key owner ready choice).run current).run env).run before := by
  cases choice with
  | known output => exact chosen_source crypto writer owner current ready (.known output) key env before
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, branch, ite_eq_left same, StateT.run]
      exact selected_source crypto owner current ready reference key env before
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other, branch, ite_eq_right same, StateT.run]
      exact chosen_source crypto writer owner current ready (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩) key env before

/-- The full source journal erases to the actual current native hidden Finish, with the existing fine-record marker projection and native-counter projection kept explicit. -/
theorem selected_erase (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : Reference n) (key : CtxKey) (env : EnvState Auxiliary)
    (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.localView
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project) <$>
      (((selected crypto owner ready reference key).run current).run env).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase before, { component with cache := before.primitive.2 }) =
      (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.localView
        RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.actualView) <$>
        (simulateQ PqxdhRecordLiftWorld.effects
          (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
            (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
              (.hidden ⟨reference.slot, (key, reference.nonce)⟩)).run current).run env)).run before := by
  rw [← selected_source crypto owner current ready reference key env]
  simp only [Functor.map_map, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project,
    erase, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.selected_source crypto writer owner current ready reference key env before component

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.environment_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.installed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.installed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.chosen_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.chosen_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.branch_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.selected_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.selected_erase
