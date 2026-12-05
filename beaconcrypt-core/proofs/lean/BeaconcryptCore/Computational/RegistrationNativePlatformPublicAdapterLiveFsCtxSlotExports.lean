-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordGame

/-! Generic target-material exports use the literal unfiltered component and fixed payload decoder. Every actual startup branch is retained, local prefix/read zeroes are discharged internally, and the selected key/result joint is mapped from one complete joint. Read callbacks satisfy the general POST-readK extension discipline, not an exact returned-core requirement. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open Component
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open CtxRomAuth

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
variable (world : CellService.World) (direction : Direction) (ordinal : Nat)

variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : RegistrationNativeExperiment.Public → A × U → Bool)
variable (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)
variable (discipline : ∀ publication, SlotClient (upper publication) core refused (ok publication) (cands publication))
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))
variable (edGetter : ∀ key, originalCrypto.edPublicBytes key = pure (configuration.view.edPublic key))
variable (mlGetter : ∀ identity, (originalLocal.auth_MldsaIdentity_public_key identity).run =
  pure (.ok (configuration.view.mldsa identity).publicKey))

include objects ensureInit serverEd ml edGetter mlGetter discipline in
/-- Exact key-retaining event comparison for EVERY disciplined upper client, event triple, target-position function and cell. The SAME original startup internally discharges all support/Ready/prefix conditions; both events are zero after the first withheld material read. No nonce stop/admission or caller whole-run certificate is used. -/
theorem withhold_exact
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion configuration.keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) :
    Pr{let result ← (Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore world (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal))}[
      StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
        (direction := direction) (ordinal := ordinal) spans tpos result = true] =
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)))
      (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
        world (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal) direction ordinal)).run
        AdaptiveCtxDynamicKnownKeys.initialSource}[
      StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
        (direction := direction) (ordinal := ordinal) spans tpos result.1 = true] := by
  exact StartupWithholding.startup_event_probability (n := n)
    (configuration := configuration) (target := target) (rootIndex := rootIndex)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (upper := upper) (work := work) (upperBefore := upperBefore) (world := world)
    (stop := RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal)
    (direction := direction) (ordinal := ordinal) (core := core) (refused := refused)
    (ok := ok) (cands := cands) (discipline := discipline)
    (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
    (edGetter := edGetter) (mlGetter := mlGetter) converted length spans tpos

/-- Actual CTX challenger code with arbitrary full upper state and no selected-key argument. Its ambient World/physical packet/Prepared use the original distributions; selected seals have no nonce admission check. -/
noncomputable def slotProgram : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option (RegistrationNativeExperiment.Public × (A × U))) :=
  StartupJoint.challenger (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal)
    direction ordinal

/-- Key-retaining withheld-slot reference over the SAME eager World and original startup. World-first sampling here is explicit analysis bookkeeping; actual original startup-first record games are connected separately without attributing a draw to their None branch. -/
noncomputable def slotReference : ProbComp (CtxKey × Option (RegistrationNativeExperiment.Public × (A × U))) := do
  let selectedWorld ← CellService.cells (fun d => if d = direction then ordinal + 1 else 1)
  let key := CellService.keyAt setup.source selectedWorld (direction, ordinal)
  (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
      (key, result.1)) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
      (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
        selectedWorld (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal)
        direction ordinal)).run AdaptiveCtxDynamicKnownKeys.initialSource

/-- Exact startup- and World-averaged selected-key/withheld-slot-result joint, with the challenger's independent uniform CTX key FIRST and fixed Envelope.decoder. Holds for every upper client (thus every SlotClient), BOTH directions and every ordinal including zero; no selected freshness or after-bad native-state equality is asserted. -/
theorem slot_joint :
    EvalDistEq
      (slotReference (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction ordinal)
      (do let key ← $ᵗ CtxKey
          (fun result : Option (RegistrationNativeExperiment.Public × (A × U)) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (slotProgram (n := n) configuration target rootIndex identityIndex identifier rng previous
                upper work upperBefore direction ordinal)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  exact StartupJoint.joint (n := n) configuration target rootIndex identityIndex identifier rng previous
    upper work upperBefore (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal)
    direction ordinal

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withhold_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withhold_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotReference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotReference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_joint

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withhold_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupWithholding.startup_event_probability]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotProgram includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.challenger]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotReference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.StartupJoint.joint]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotProgram excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret]
