-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall
/-! The actual selected Beacon material stage is compiled through its public corrected opening result and original source installation/abort continuation. The legitimate source application stays private; its chosen value does not enter the public stage program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient
open CtxRomAuth AdaptiveCtxReceive
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadReceiver (CompletedPublic publicFinish)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication (selected)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall (observe restore)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler (Allowed)
variable {n : Nat} {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}

private theorem environment_safe (query : (EnvEffects n).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query) Allowed := by
  rcases query with coin | capability
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · cases capability <;> simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      PqxdhServerAuthCtxAmbient.hash, Allowed,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed]

private theorem environment_program_safe {A : Type} (work : OracleComp (EnvEffects n) A) :
    AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (environment_safe query) ih

private theorem installed_safe (owner current : SelectedOwner source) (slot : Slot n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    AllQueriesSatisfy (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner (fun _ => .hidden slot) result).run current).run env) Allowed := by
  rw [← RegistrationNativePlatformBeaconMaterialFrontend.installed_run]
  exact environment_program_safe _

def charged (ready : RegistrationBeaconReferenceRoot.Ready) (before : EnvState Auxiliary) : EnvState Auxiliary :=
  let initial := {before with recordRequests := before.recordRequests ++ [.initialKdf]}
  if RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
  then {initial with recordRequests := initial.recordRequests ++ [.ratchetKdf]} else initial

noncomputable def rest (owner current : SelectedOwner source) (slot : Slot n)
    (result : RustM (core.result.Result CompletedPublic pqxdh.BeaconAborted)) (env : EnvState Auxiliary) :=
  observe <$> (((RegistrationNativePlatformBeaconMaterialFrontend.installed
    RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner (fun _ => .hidden slot)
    (restore result)).run (selected current)).run env)

private theorem rest_safe (owner current : SelectedOwner source) (slot : Slot n)
    (result : RustM (core.result.Result CompletedPublic pqxdh.BeaconAborted)) (env : EnvState Auxiliary) :
    AllQueriesSatisfy (rest owner current slot result env) Allowed :=
  (isQueryBound_map_iff _ _ () _ _).mpr (installed_safe owner (selected current) slot (restore result) env)

noncomputable def publicProgram (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) := do
  let opened ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client ready.descriptor reference.nonce RegistrationBeaconSeed.fixedSeed)
  RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile
    (rest owner current reference.slot opened (charged ready env))
    (rest_safe owner current reference.slot opened (charged ready env))

/-- The literal selected material stage reaches its actual corrected opening and same charged environment before installation, with application erasure applied only by the public observer. -/
theorem selected_normal (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    observe <$> (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env) =
      (do let opened ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx
            (publicFinish <$> RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client ready.descriptor reference.nonce RegistrationBeaconSeed.fixedSeed)
          rest owner current reference.slot opened (charged ready env)) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  by_cases valid : RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
  all_goals
    simp only [valid, ite_true, ite_false, charged,
      RegistrationBeaconMaterialRead.charge, StateT.run_bind, StateT.run_lift, StateT.run_modify,
      pure_bind, bind_pure_comp, map_bind, bind_map_left, simulateQ_map]
    apply bind_congr
    intro opened
    exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.installed _ owner current reference.slot opened _

/-- The entire actual selected material Finish, including its source record journal, install/refusal/abort effects and legitimate application observer, has the exact public ideal law in the same full World/reduction state. -/
theorem source_law (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState n) :
    Prod.map observe RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.ideal decode)
        (publicProgram owner current ready reference env)).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project before) := by
  have normal := congrArg (fun work => Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto) work).run before)
    (selected_normal owner current ready reference env)
  have restLaw := fun result state => RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.program_source
    decode crypto (rest owner current reference.slot result (charged ready env))
    (rest_safe owner current reference.slot result (charged ready env)) state
  have opening := RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening.client_source decode crypto
    ready.descriptor reference.nonce RegistrationBeaconSeed.fixedSeed before
  have continued := congrArg (fun draw => draw >>= fun result =>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.ideal decode)
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile
        (rest owner current reference.slot result.1 (charged ready env))
        (rest_safe owner current reference.slot result.1 (charged ready env)))).run result.2) opening
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at normal
  apply normal.trans
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  simp_rw [restLaw]
  simpa only [publicProgram, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map,
    Functor.map_map, bind_map_left, Prod.map, id_eq] using continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.charged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.charged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.publicProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.publicProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.selected_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.selected_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.source_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.source_law
