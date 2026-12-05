-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentStartup

/-! Exact event comparison is averaged over the SAME original attached physical startup and ONE Prepared. Local constructor support/Ready facts are derived by the actual branch; no final startup-success, invariant, body or desired-event certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open CtxRomAuth
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A J U : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (rootIndex : Nat) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : RegistrationNativeExperiment.Public → A × U → Bool)
variable (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)
variable (discipline : ∀ publication, SlotClient (upper publication) core refused (ok publication) (cands publication))
variable (extra : RegistrationNativeExperiment.Public → A × U → Bool)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))
variable (edGetter : ∀ key, originalCrypto.edPublicBytes key = pure (configuration.view.edPublic key))
variable (mlGetter : ∀ identity, (originalLocal.auth_MldsaIdentity_public_key identity).run =
  pure (.ok (configuration.view.mldsa identity).publicKey))

open Classical in
/-- The same key-retaining event is false at actual startup None and otherwise retains its complete pure selector/key test. -/
noncomputable def selectedEvent (key : CtxKey) : Option (RegistrationNativeExperiment.Public × (A × U)) → Bool
  | none => false
  | some (publication, result) => extra publication result &&
      (ok publication result && !decide (key ∈ cands publication result))

include objects ensureInit serverEd ml edGetter mlGetter discipline in
/-- LOCAL successful actual packet branch: original constructor contracts internally supply the full cold prefix/cache. The final startup theorem eliminates this returned-Ready binder by case analysis on the SAME draw. -/
theorem ready_probability
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion configuration.keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (actual : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : actual.val.1.ready = some ready)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared
    Pr{let result ← (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
        ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run (upperBefore ready.initial.public))).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
          (RegistrationNativeKemServerState.project ready.initial.state, previous))))}[
      (extra ready.initial.public result.1 && (ok ready.initial.public result.1 &&
        !decide (CellService.keyAt setup.source world (direction, ordinal) ∈ cands ready.initial.public result.1))) = true] =
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)))
      (ClientRun.ctxRun cfg rootIndex target world stop direction ordinal
        (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public) previous ready)).run
        AdaptiveCtxDynamicKnownKeys.initialSource}[
      (extra ready.initial.public result.1 && (ok ready.initial.public result.1 &&
        !decide (CellService.keyAt setup.source world (direction, ordinal) ∈ cands ready.initial.public result.1))) = true] := by
  let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
    configuration ready.initial.created ready.initial.credential target prepared
  have law := InitializedWithholding.withhold_ctx_ready
    (cfg := cfg) (rootIndex := rootIndex) (target := target) (world := world) (stop := stop)
    (direction := direction) (ordinal := ordinal) (upper := upper ready.initial.public)
    (work := work ready.initial.public) (upperBefore := upperBefore ready.initial.public)
    (generator := configuration.generator) (view := configuration.view) (views := views) (objects := objects)
    (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml) (edGetter := edGetter) (mlGetter := mlGetter)
    (core := core) (refused := refused) (ok := ok ready.initial.public) (cands := cands ready.initial.public)
    (discipline := discipline ready.initial.public) (converted := converted) (length := length)
    (previous := previous) (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
    (packet := actual) (ready := ready) (returned := returned)
    (nativeExtra := fun result => extra ready.initial.public result.1)
  have sameSetup : cfg.setup = setup := rfl
  simpa only [sameSetup, ClientRun.ctxRun, simulateQ_map, StateT.run_map, prEvent_map] using law

include objects ensureInit serverEd ml edGetter mlGetter discipline in
/-- Exact event probability after the SAME whole original startup and ONE Prepared, including explicit None. Actual packet support and returned Ready equality are supplied internally; only original constructor/crypto contracts and the stated per-query client discipline remain. -/
theorem startup_probability
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion configuration.keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    Pr{let result ← (Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore world stop)}[
      selectedEvent ok cands extra (CellService.keyAt setup.source world (direction, ordinal)) result = true] =
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)))
      (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore world stop direction ordinal)).run AdaptiveCtxDynamicKnownKeys.initialSource}[
      selectedEvent ok cands extra (CellService.keyAt setup.source world (direction, ordinal)) result.1 = true] := by
  rw [Startup.ctx_run]
  unfold Startup.native
  simp only [map_bind]
  apply OracleComp.prEvent_bind_congr_of_support
  intro actual _supported
  cases returned : actual.val.1.ready with
  | none => simp only [map_pure, selectedEvent]
  | some ready =>
    dsimp only
    simp only [map_bind]
    apply OracleComp.prEvent_bind_congr_of_support
    intro prepared _preparedSupported
    have law := ready_probability
      (configuration := configuration) (target := target) (rootIndex := rootIndex)
      (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
      (upper := upper) (work := work) (upperBefore := upperBefore) (world := world) (stop := stop)
      (direction := direction) (ordinal := ordinal) (core := core) (refused := refused)
      (ok := ok) (cands := cands) (discipline := discipline) (extra := extra)
      (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
      (edGetter := edGetter) (mlGetter := mlGetter) (converted := converted) (length := length)
      (actual := actual) (ready := ready) (returned := returned) (prepared := prepared)
    simp only [bind_pure_comp]
    simpa only [selectedEvent, map_pure, simulateQ_map, StateT.run_map,
      Functor.map_map, bind_pure_comp, prEvent_map, Function.comp_def] using law

open Classical in
/-- The COMPLETE original event triple and target position, including root, BOTH lineage exclusions and the selected-key test. Startup None is false. -/
noncomputable def eventK
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) :
    Option (RegistrationNativeExperiment.Public × (A × U)) → Bool
  | none => false
  | some (publication, result) => CellService.eventK setup.source world
      (fun value => ok publication value && decide (tpos publication value = some (direction, ordinal)))
      (spans publication) (cands publication) (tpos publication) result

omit material platform ed primitives [PublicWrapperPlatform.Allocator]
    [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
    [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto
    [AdapterServerConstructorPrimitive.Standard] in
/-- Exact pure factorization for EVERY event triple/position. Off-coordinate outcomes become false internally, without a selector certificate. -/
theorem event_factor
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat))
    (result : Option (RegistrationNativeExperiment.Public × (A × U))) :
    selectedEvent ok cands (fun publication value =>
      decide (tpos publication value = some (direction, ordinal)) &&
      CellService.event setup.source world (fun _ => true) (spans publication) (cands publication) value)
      (CellService.keyAt setup.source world (direction, ordinal)) result =
    eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
      (direction := direction) (ordinal := ordinal) spans tpos result := by
  classical
  cases result with
  | none => rfl
  | some result =>
    rcases result with ⟨publication, result⟩
    rw [eventK, RecordEvent.event_at]
    simp only [selectedEvent, CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, Bool.true_and]
    ac_rfl

include objects ensureInit serverEd ml edGetter mlGetter discipline in
/-- Whole original startup comparison for EVERY event triple and target-position function at EVERY cell, including server-to-beacon zero. All support/Ready/source-prefix conditions are discharged internally from the SAME actual startup. -/
theorem startup_event_probability
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion configuration.keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) :
    Pr{let result ← (Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore world stop)}[
      eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
      (direction := direction) (ordinal := ordinal) spans tpos result = true] =
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)))
      (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore world stop direction ordinal)).run AdaptiveCtxDynamicKnownKeys.initialSource}[
      eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
      (direction := direction) (ordinal := ordinal) spans tpos result.1 = true] := by
  have law := startup_probability (n := n)
    (configuration := configuration) (target := target) (rootIndex := rootIndex)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (upper := upper) (work := work) (upperBefore := upperBefore) (world := world) (stop := stop)
    (direction := direction) (ordinal := ordinal) (core := core) (refused := refused)
    (ok := ok) (cands := cands) (discipline := discipline)
    (extra := fun publication value => decide (tpos publication value = some (direction, ordinal)) &&
      CellService.event setup.source world (fun _ => true) (spans publication) (cands publication) value)
    (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
    (edGetter := edGetter) (mlGetter := mlGetter) (converted := converted) (length := length)
  simpa only [event_factor] using law

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.selectedEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.selectedEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.ready_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.ready_probability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_probability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.eventK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.eventK

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.event_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.event_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_event_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_event_probability

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.ready_probability includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWithholding.withhold_ctx_ready]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_probability includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.ready_probability,
  OracleComp.prEvent_bind_congr_of_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.eventK includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.event_factor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.event_at]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_event_probability includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_probability,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.event_factor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.selectedEvent excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret]
