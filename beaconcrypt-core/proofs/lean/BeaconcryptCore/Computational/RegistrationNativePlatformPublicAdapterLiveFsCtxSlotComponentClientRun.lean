-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitializedWord

/-! The actual arbitrary-upper client compiles literally through directional cells and the existing monotone Known compiler to the unfiltered CTX component interface. The complete Word/counter/source carrier is retained in the operational law; the separately named output marginal keeps the full upper result/state. No final discipline, event or sampling conclusion is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A J U : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget} {upperSpec : OracleSpec J}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
variable (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : OracleComp upperSpec A) (upperBefore : U)
variable (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)

/-- Literal CTX syntax, including the actual complete Word and monotone known-history counter. There is no selected key argument, source interpreter, nonce admission check or added query. The selected-world independence is established separately by the sampling law. -/
noncomputable def ctxRunFull : OracleComp AdaptiveCtxDynamicKnownKeys.Spec ((A × (U × State n source P KemSK)) × Nat) :=
  (simulateQ Known.compiler
    (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      (InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready))).run 0

/-- The CTX client's output marginal retains the complete public upper result/state; private Word and allocation-counter coordinates are erased only by this explicit final pure map. -/
noncomputable def ctxRun : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (A × U) :=
  (fun result => (result.1.1, result.1.2.1)) <$>
    ctxRunFull cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready

/-- The record client is the literal instance of the same arbitrary-upper CTX run, with the original ledger, publication, initial core and refused owner. Generic event/joint exports and their record corollaries are proved separately. -/
noncomputable def recordCtxRun (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) A) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec
      (A × RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK) :=
  ctxRun cfg rootIndex target world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
      ready.initial.public.serverKeyId bounds (some target.2.val))
    (adversary ready.initial.public) RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH previous ready

/-- Exact full operational interpretation at the required fixed Envelope decoder and UNFILTERED component. Every returned Word/counter/source coordinate comes from the SAME computation. -/
theorem source_full_run (key : CtxKey) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        (InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready))).run
      (0, AdaptiveCtxDynamicKnownKeys.initialSource) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
          RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
          (ctxRunFull cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)).run
          AdaptiveCtxDynamicKnownKeys.initialSource := by
  simpa only [ctxRunFull] using Component.program_run
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
    (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      (InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready))
    0 AdaptiveCtxDynamicKnownKeys.initialSource

/-- The named output projection is an exact marginal of that full run. It does not infer a joint state law from separate projections. -/
theorem source_run (key : CtxKey) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
      (ctxRun cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)).run
        AdaptiveCtxDynamicKnownKeys.initialSource =
      (fun result => (result.1.1, result.1.2.1)) <$>
        (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
          (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
            (InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready))).run
          (0, AdaptiveCtxDynamicKnownKeys.initialSource) := by
  rw [ctxRun, simulateQ_map, StateT.run_map, source_full_run]
  simp only [Functor.map_map]

/-- The actual fully retained CTX run derives its complete Word/CTX prefix internally from cold initialization and the SAME support; no final caller prefix/source/nonce or upper discipline certificate occurs. -/
theorem source_prefix
    (result : ((A × (U × State n source P KemSK)) × Nat) × AdaptiveCtxDynamicKnownKeys.SourceState)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
          (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (ctxRunFull cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)).run
        AdaptiveCtxDynamicKnownKeys.initialSource)) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) (result.1.2, result.2) result.1.1.2.2 := by
  have reached : (result.1.1, (result.1.2, result.2)) ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        (InitializedWord.clientWork cfg rootIndex target upper work upperBefore previous ready))).run
        (0, AdaptiveCtxDynamicKnownKeys.initialSource)) := by
    rw [source_full_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact InitializedWord.client_prefix cfg rootIndex target world stop direction ordinal upper work upperBefore
    previous ready _ reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRunFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRunFull

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.recordCtxRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.recordCtxRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_full_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_full_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRunFull includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.clientWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRunFull excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sourceWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRunFull includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRun includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRunFull]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.recordCtxRun includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRun,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_full_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_full_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.source_full_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_prefix]
