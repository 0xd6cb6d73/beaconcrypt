-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentReadHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotColdSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-! Actual constructor support supplies the same original cold state and internally initializes the complete component prefix. The source-only adaptive comparison uses the original initialized runtime, arbitrary previous platform state and full returned Ready; no caller initial-cache, whole-program source or final invariant certificate is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Every upper state is retained literally while its actual adaptive client runs over the unchanged component Word service from the same Ready and previous platform state. No SlotClient or final event premise is required to define this runtime computation. -/
noncomputable def clientWork {J U : Type} {upperSpec : OracleSpec J}
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    OracleComp ServiceSpec (A × (U × State n source P KemSK)) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack upper
    (wordQueries (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)) work).run
    (upperBefore, cold (RegistrationNativeKemServerState.project ready.initial.state, previous))

/-- Exact operational reassociation of the SAME complete upper/client and Word run, retaining every returned upper field and actual reached Word. -/
theorem client_work_run {J U : Type} {upperSpec : OracleSpec J}
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    clientWork cfg rootIndex target upper work upperBefore previous ready =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (wordQueries (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
          ((simulateQ upper work).run upperBefore)).run
          (cold (RegistrationNativeKemServerState.project ready.initial.state, previous)) := by
  have law := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run upper
    (wordQueries (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
    work upperBefore (cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
  have back := congrArg (fun actual => (fun result => (result.1.1, (result.1.2, result.2))) <$> actual) law
  simpa only [Functor.map_map, id_map', clientWork] using back.symm

/-- Actual component work derives its complete reached prefix from the cold compiler state, including every adaptive hidden read and changing CTX field. This structural fact does not assert an empty original cache for an arbitrary Ready. -/
theorem slot_program_prefix (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (wordQueries (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target) work).run
          (cold (RegistrationNativeKemServerState.project ready.initial.state, previous))))).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource))) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2 := by
  exact word_program_prefix (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target world stop direction ordinal work _ _
    (cold_prefix_inv _ _) result supported

/-- The reference comparison independently preserves the SAME-supported complete reached prefix from its internally initialized cold state. -/
theorem source_program_prefix (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (result : A × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ
      (sourceWord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
        rootIndex target world stop direction ordinal) work).run
      (cold (RegistrationNativeKemServerState.project ready.initial.state, previous),
        (0, AdaptiveCtxDynamicKnownKeys.initialSource)))) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2.2 result.2.1 := by
  exact Component.source_program_prefix (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target world stop direction ordinal work _ _
    (cold_prefix_inv _ _) result supported

/-- Every adaptive upper client derives its full reached Word/CTX prefix from the SAME actual supported initialized run, retaining all upper-state fields. No upper read discipline or caller final invariant is used for this structural preservation fact. -/
theorem client_prefix {J U : Type} {upperSpec : OracleSpec J}
    (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
    (work : OracleComp upperSpec A) (upperBefore : U)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (result : (A × (U × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        (clientWork cfg rootIndex target upper work upperBefore previous ready))).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource))) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2.2 := by
  rw [client_work_run, simulateQ_map, simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact slot_program_prefix cfg rootIndex target world stop direction ordinal previous ready
    ((simulateQ upper work).run upperBefore) actual reached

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

include objects ensureInit serverEd ml edGetter mlGetter in
/-- The SAME actual supported physical packet supplies the exact original initialized native run for every adaptive reference program. Original constructor/conversion/length contracts suffice; the incoming full prefix and initial cache equality are both discharged internally. -/
theorem source_program_projection
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      cfg.setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    Prod.map id (fun state => projectState key state.2.2.cache state.1) <$>
      (simulateQ (sourceWord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
        rootIndex target world stop direction ordinal) work).run
        (cold (RegistrationNativeKemServerState.project ready.initial.state, previous),
          (0, AdaptiveCtxDynamicKnownKeys.initialSource)) =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target) work).run
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
            (RegistrationNativeKemServerState.project ready.initial.state, previous))) := by
  dsimp only
  have law := Component.source_program_projection
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target world stop direction ordinal converted length work
    (cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
    (0, AdaptiveCtxDynamicKnownKeys.initialSource) (cold_prefix_inv _ _)
  dsimp only at law
  rw [initialized_cold_source cfg.setup generator view views objects ensureInit serverEd ml edGetter mlGetter
    previous identityIndex identifier rng packet ready returned] at law
  exact law

end ActualConstructor
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.clientWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.clientWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_work_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.slot_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.slot_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.source_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.source_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.source_program_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.source_program_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.clientWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.clientWork excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sourceWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_work_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.slot_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.source_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_work_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.slot_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.source_program_projection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_projection,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv]
