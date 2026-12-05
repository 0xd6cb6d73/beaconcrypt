-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWithholding

/-! The same actual initialized packet discharges the local cold prefix/cache facts. Complete operational tuple maps connect the withheld-read component Word with the actual Known-compiled CTX program, retaining the full upper/Word/counter/source state before explicit event projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A J U : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget} {Upper : OracleSpec J}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
variable (upper : QueryImpl Upper (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : OracleComp Upper A) (upperBefore : U)

/-- Exact SAME-run upper/Word/counter/source reassociation at the fixed decoder and unfiltered component. No upper discipline or caller prefix/source/nonce condition is needed for this operational law. -/
theorem slot_full_run (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    (simulateQ (interpretedWord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
      rootIndex target world stop direction ordinal) ((simulateQ upper work).run upperBefore)).run (cold (RegistrationNativeKemServerState.project ready.initial.state, previous), (0, AdaptiveCtxDynamicKnownKeys.initialSource)) =
      (fun result : ((A × (U × State n source P KemSK)) × Nat) × AdaptiveCtxDynamicKnownKeys.SourceState =>
        ((result.1.1.1, result.1.1.2.1), (result.1.1.2.2, (result.1.2, result.2)))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
          RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
          (CellService.keyAt cfg.setup.source world (direction, ordinal)))
          (ClientRun.ctxRunFull cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)).run
            AdaptiveCtxDynamicKnownKeys.initialSource := by
  have actual := ClientRun.source_full_run cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready
    (CellService.keyAt cfg.setup.source world (direction, ordinal))
  rw [InitializedWord.client_work_run, simulateQ_map, simulateQ_map, StateT.run_map] at actual
  rw [Component.interpret_program_run] at actual
  have back := congrArg (fun computation => (fun result :
      (A × (U × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
        ((result.1.1, result.1.2.1), (result.1.2.2, result.2))) <$> computation) actual
  simpa only [Functor.map_map, id_map', interpretedWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime] using back

section ActualConstructor
variable [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract generator view cfg.setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))
variable (edGetter : ∀ key, originalCrypto.edPublicBytes key = pure (view.edPublic key))
variable (mlGetter : ∀ identity, (originalLocal.auth_MldsaIdentity_public_key identity).run = pure (.ok (view.mldsa identity).publicKey))
variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : A × U → Bool) (cands : A × U → List CtxKey)
variable (discipline : SlotClient upper core refused ok cands)

include objects ensureInit serverEd ml edGetter mlGetter discipline in
/-- The SAME actual physical packet and its OWN returned Ready internally discharge both the cold prefix and source-cache facts. This is the local successful startup branch, retaining original constructor contracts and arbitrary previous P. -/
theorem withhold_ready
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      cfg.setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (nativeExtra : (A × U) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK → Bool) :
    Pr{let result ← (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
        ((simulateQ upper work).run upperBefore)).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold (RegistrationNativeKemServerState.project ready.initial.state, previous))))}[
      (nativeExtra result && (ok result.1 && !decide (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈ cands result.1))) = true] =
    Pr{let result ← (simulateQ (interpretedWord
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target world stop direction ordinal)
      ((simulateQ upper work).run upperBefore)).run (cold (RegistrationNativeKemServerState.project ready.initial.state, previous), (0, AdaptiveCtxDynamicKnownKeys.initialSource))}[
      (nativeExtra (result.1, projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2.2.2.cache result.2.1) &&
        (ok result.1 && !decide (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈ cands result.1))) = true] := by
  have actual := Withholding.withhold_native
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target world stop direction ordinal upper core refused ok cands discipline converted length work upperBefore
    (cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
    (0, AdaptiveCtxDynamicKnownKeys.initialSource) (cold_prefix_inv _ _) nativeExtra
  rw [initialized_cold_source cfg.setup generator view views objects ensureInit serverEd ml edGetter mlGetter
    previous identityIndex identifier rng packet ready returned] at actual
  exact actual

include objects ensureInit serverEd ml edGetter mlGetter discipline in
/-- The initialized exact event comparison reaches the literal Known-compiled, unfiltered component program. The SAME complete CTX result supplies the reached cache and Word to the native event projection; startup branch matching remains local for later sampling. -/
theorem withhold_ctx_ready
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      cfg.setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (nativeExtra : (A × U) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK → Bool) :
    Pr{let result ← (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
        ((simulateQ upper work).run upperBefore)).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold (RegistrationNativeKemServerState.project ready.initial.state, previous))))}[
      (nativeExtra result && (ok result.1 && !decide (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈ cands result.1))) = true] =
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
      (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (ClientRun.ctxRunFull cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)).run
        AdaptiveCtxDynamicKnownKeys.initialSource}[
      (nativeExtra ((result.1.1.1, result.1.1.2.1),
        projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2.cache result.1.1.2.2) &&
        (ok (result.1.1.1, result.1.1.2.1) && !decide (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈
          cands (result.1.1.1, result.1.1.2.1)))) = true] := by
  have actual := withhold_ready cfg rootIndex target world stop direction ordinal upper work upperBefore
    generator view views objects ensureInit serverEd ml edGetter mlGetter core refused ok cands discipline
    converted length previous identityIndex identifier rng packet ready returned nativeExtra
  rw [slot_full_run, prEvent_map] at actual
  exact actual

end ActualConstructor
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.slot_full_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.slot_full_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ctx_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ctx_ready

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.slot_full_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_full_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ready includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ctx_ready includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ready,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.slot_full_run,
  prEvent_map]
