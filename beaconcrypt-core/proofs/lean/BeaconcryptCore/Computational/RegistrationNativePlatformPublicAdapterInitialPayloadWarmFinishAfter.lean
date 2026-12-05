-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower

/-! The complete corrected Finish materialization has an exact native dictionary over the same backend, World and shared cache. Its source equality erases only unused operational component history and the previously named private record-request instrumentation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage (normalize)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (project world)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (localView restoreChoice)
variable {n : Nat} {ι KemSK ProviderState Reader Response Auxiliary : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table actualDemand)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (LocalResult)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View demand)

noncomputable def terminal {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (reply : RustM (Option Pqxdh.Bytes)) (env : EnvState Auxiliary) :
    StateT (View n KemSK ProviderState) ProbComp (LocalResult mldsa Auxiliary) := fun before =>
  (fun result => (localView result.1,(before.1,result.2))) <$>
    (simulateQ world (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner *> pure reply).run current).run env)).run before.2

noncomputable def after {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    StateT (View n KemSK ProviderState) ProbComp (LocalResult mldsa Auxiliary) :=
  match result with
  | .fail error => terminal owner current (.fail error) env
  | .div => terminal owner current .div env
  | .ok none => terminal owner current (.ok none) env
  | .ok (some ready) => RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.complete
      setup codec route wire sign seed scalar candidate provider owner current ready env

/-- The actual terminal abort forwards its original failure/default result and updates the same source World/cache, without material demand. -/
theorem terminal_source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (owner current : SelectedOwner mldsa)
    (reply : RustM (Option Pqxdh.Bytes)) (env : EnvState Auxiliary) (before : Source n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((RegistrationNativePlatformBeaconMaterialFrontend.abort
            RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment owner *> pure reply).run current).run env))).run
        (normalize before) =
      (terminal owner current reply env).run (view before) := by
  let work := (((RegistrationNativePlatformBeaconMaterialFrontend.abort
    (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner *> pure reply).run current).run env)
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment.source
    setup codec route wire sign seed scalar candidate provider key work before
  have observed := congrArg (Functor.map (Prod.map localView id)) actual
  simp only [work, RegistrationNativePlatformBeaconMaterialFrontend.abort, seqRight_eq,
    bind_pure_comp, Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment,
    terminal, StateT.run, project, view, Prod.map, id_eq] at observed ⊢
  convert observed using 1; rfl

/-- Every corrected post-preparation branch, including authentication/root failure and complete materialization, uses the exact native source dictionary. -/
theorem source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (owner current : SelectedOwner mldsa) (result : RustM (Option RegistrationBeaconReferenceRoot.Ready))
    (env : EnvState Auxiliary) (before : State n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after setup.source wire.frameWrite selectedSlot knownKeys owner result).run current).run env))).run
        (embed (table selectedSlot key knownKeys nonces) before) =
      (after setup codec route wire sign seed scalar candidate provider owner current result env).run
        (view (embed (table selectedSlot key knownKeys nonces) before)) := by
  cases result with
  | fail error =>
    exact terminal_source setup codec route wire sign seed scalar candidate provider key ordinaryScalar owner current (.fail error) env (embed (table selectedSlot key knownKeys nonces) before)
  | div =>
    exact terminal_source setup codec route wire sign seed scalar candidate provider key ordinaryScalar owner current .div env (embed (table selectedSlot key knownKeys nonces) before)
  | ok result => cases result with
    | none =>
      exact terminal_source setup codec route wire sign seed scalar candidate provider key ordinaryScalar owner current (.ok none) env (embed (table selectedSlot key knownKeys nonces) before)
    | some ready =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.stage_source setup codec route wire sign seed scalar candidate provider key
        ordinaryScalar selectedSlot knownKeys nonces owner current ready env before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.terminal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.terminal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.source
