-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete

/-! Exact current Finish material dispatch at an arbitrary reached World/cache. The local observation clears only the existing write-only request journal, while preserving the full owner phase, application, public outcome and actual source World/cache. No nonce or alias probability statement is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishDispatch
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State project actualView world)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (localView restoreChoice)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {Auxiliary : Type}

/-- Every source material branch uses the literal corrected Finish and same retained World/cache, including malformed openings, replay and all owner transitions. -/
theorem branch_native (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n)
    (key : CtxKey) (env : EnvState Auxiliary) (before : State n) :
    Prod.map localView project <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env)).run before =
    Prod.map localView id <$>
      (simulateQ world
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
            (restoreChoice key selectedSlot knownKeys choice)).run current).run env)).run (project before) := by
  let original := RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore before.1 before.2.cache
  let work := (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
    (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
      (restoreChoice key selectedSlot knownKeys choice)).run current).run env)
  have compiled := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.branch_source
    crypto writer owner current ready selectedSlot knownKeys choice key env original before.2
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_program_actual
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto.crypto key work original before.2
  have observed := congrArg (Functor.map (Prod.map localView id)) native
  have equality : (Prod.map localView actualView) <$> (simulateQ PqxdhRecordLiftWorld.effects work).run original =
      (Prod.map localView id) <$> (simulateQ world work).run (actualView original) := by
    simp only [Functor.map_map, Prod.map, id_eq] at observed
    convert observed using 1; rfl
  have erased : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase original = before.1 :=
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore before.1 before.2.cache
  have cached : original.primitive.2 = before.2.cache := rfl
  have viewed : actualView original = project before := by
    change (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase original, original.primitive.2) = (before.1,before.2.cache)
    rw [erased, cached]
  have joined := compiled.trans equality
  simp only [erased, cached, viewed] at joined
  convert joined using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishDispatch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishDispatch.branch_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishDispatch.branch_native
