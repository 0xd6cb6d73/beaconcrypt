-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotExports

/-! The literal record client is a concrete instance of the generic exports. The actual original probed atDepth game is connected through the proved startup-order/full tuple bridge, with every root/lineage/key/history gate and every startup failure retained. No new caller client/body/source or nonce certificate is required. -/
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
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))
variable (edGetter : ∀ key, originalCrypto.edPublicBytes key = pure (configuration.view.edPublic key))
variable (mlGetter : ∀ identity, (originalLocal.auth_MldsaIdentity_public_key identity).run =
  pure (.ok (configuration.view.mldsa identity).publicKey))

variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (ordinal : Nat)
variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)

private noncomputable def recordUpper (publication : RegistrationNativeExperiment.Public) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P)
      (StateT (StateG CellService.Handle source KemSK)
        (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
    publication.serverKeyId bounds (some target.2.val)

omit material platform ed primitives [PublicWrapperPlatform.Allocator]
    [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
    [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto
    [AdapterServerConstructorPrimitive.Standard] in
private theorem recordDiscipline (publication : RegistrationNativeExperiment.Public) :
    SlotClient (recordUpper (source := source) (setup := setup) target bounds publication) id (some target.2.val)
      (RecordEvent.ok setup.source.crypto budget filter guess target winning) RecordEvent.candidates := by
  have actual := RecordEvent.client (source := source) (KemSK := KemSK)
    (crypto := setup.source.crypto) (budget := budget) (filter := filter) (guess := guess)
    (target := target) (winning := winning)
    (lastOf := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last)
    (serverKid := publication.serverKeyId) (bounds := bounds) (refused := some target.2.val)
    (selector := fun _ => true)
  simpa only [recordUpper, Bool.and_true] using actual

/-- The generic key-free CTX program instantiated at the literal original record ledger and actual empty core. -/
noncomputable def recordSlotProgram : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option (RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK))) :=
  slotProgram (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction ordinal

/-- The SAME generic withheld-slot key/result joint reference at the literal record client. -/
noncomputable def recordSlotReference : ProbComp
    (CtxKey × Option (RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK))) :=
  slotReference (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction ordinal

/-- The record uniform-key joint is a COROLLARY of the generic slot_joint, retaining the SAME actual complete record upper state and startup None. -/
theorem record_slot_joint :
    EvalDistEq
      (recordSlotReference (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction ordinal)
      (do let key ← $ᵗ CtxKey
          (fun result : Option (RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) ×
              AdaptiveCtxDynamicKnownKeys.SourceState => (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
              (recordSlotProgram (n := n) configuration target identityIndex identifier rng previous bounds adversary
                index direction ordinal)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  exact slot_joint (n := n) configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction ordinal

omit material platform ed primitives [PublicWrapperPlatform.Allocator]
    [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
    [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto
    [AdapterServerConstructorPrimitive.Standard] in
private theorem record_option_event (world : CellService.World)
    (result : Option (RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK))) :
    RecordGame.observe (fun selectedWorld _ value => RecordGame.record_event (setup := setup)
      target filter guess winning (direction, ordinal) selectedWorld value) world result =
    StartupWithholding.eventK (setup := setup) (world := world) (direction := direction) (ordinal := ordinal)
      (ok := fun _ => RecordEvent.ok setup.source.crypto budget filter guess target winning)
      (cands := fun _ => RecordEvent.candidates)
      (fun _ => RecordEvent.span setup.source.crypto budget)
      (fun _ => RecordEvent.position setup.source.crypto budget) result := by
  cases result with
  | none => rfl
  | some pair => cases pair; rfl

/-- The complete original record event on the unfiltered withheld-slot run, retaining the SAME eager World, original startup and every None outcome. -/
noncomputable def recordSlotGame : ProbComp Bool := do
  let world ← CellService.cells (fun other => if other = direction then ordinal + 1 else 1)
  let key := CellService.keyAt setup.source world (direction, ordinal)
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
    (Startup.ctx (n := n) configuration target index.val identityIndex identifier rng previous
      (recordUpper (source := source) (setup := setup) target bounds) adversary
      (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
      world (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction ordinal)
      direction ordinal)).run AdaptiveCtxDynamicKnownKeys.initialSource
  pure (RecordGame.observe (fun selectedWorld _ value => RecordGame.record_event (setup := setup)
    target filter guess winning (direction, ordinal) selectedWorld value) world result.1)

include objects ensureInit serverEd ml edGetter mlGetter in
/-- The ORIGINAL UNSTOPPED probed atDepth(stage=depth) event probability equals its full key-retaining withheld-slot event, as a COROLLARY of generic withhold_exact. Concrete read/core discipline, actual startup facts and BOTH post-read zeroes are discharged internally, without a caller certificate. -/
theorem record_withhold_exact
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion configuration.keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    Pr{let bit ← (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n)
      configuration identityIndex identifier rng bounds adversary budget filter guess previous target index
      direction ordinal ordinal winning)}[bit = true] =
    Pr{let bit ← (recordSlotGame (n := n) configuration target identityIndex identifier rng previous bounds adversary
      index direction ordinal filter guess winning)}[bit = true] := by
  have original := RecordGame.record_atDepth (n := n) configuration target identityIndex identifier rng previous
    bounds adversary filter guess winning index direction ordinal
  rw [← original.prEvent_eq (fun bit => bit = true)]
  unfold recordSlotGame
  simp only [map_bind]
  apply OracleComp.prEvent_bind_congr_of_support
  intro world _supported
  have compared := withhold_exact (n := n)
    (configuration := configuration) (target := target) (rootIndex := index.val)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (upper := recordUpper (source := source) (setup := setup) target bounds) (work := adversary)
    (upperBefore := fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
    (world := world) (direction := direction) (ordinal := ordinal) (core := id) (refused := some target.2.val)
    (ok := fun _ => RecordEvent.ok setup.source.crypto budget filter guess target winning)
    (cands := fun _ => RecordEvent.candidates)
    (discipline := recordDiscipline (setup := setup) target bounds filter guess winning)
    (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
    (edGetter := edGetter) (mlGetter := mlGetter) converted length
    (fun _ => RecordEvent.span setup.source.crypto budget)
    (fun _ => RecordEvent.position setup.source.crypto budget)
  have upperEq : recordUpper (source := source) (setup := setup) target bounds =
      (fun publication => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
        publication.serverKeyId bounds (some target.2.val)) := by
    funext publication
    rfl
  rw [upperEq] at compared ⊢
  simpa only [← record_option_event, map_bind, map_pure, pure_bind, bind_pure_comp,
    Functor.map_map, prEvent_map] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotReference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotReference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_slot_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_slot_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_withhold_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_withhold_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotProgram includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotProgram,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotReference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotReference]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_slot_joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_joint]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotGame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_withhold_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withhold_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_atDepth,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.client]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSlotProgram excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret]
