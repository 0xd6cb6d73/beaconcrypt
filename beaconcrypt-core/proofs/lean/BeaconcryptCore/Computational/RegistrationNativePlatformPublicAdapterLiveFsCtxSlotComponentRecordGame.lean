-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentStartupJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldDefinitions

/-! The original record game keeps its actual packet, OWN Ready, ONE Prepared, probe and complete event. Only independent probability prefixes are reordered; actual None stays false, and no World draw is attributed to the original None branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open CtxRomAuth

private theorem optional_order {Packet Ready Prepared World Result : Type}
    (packets : ProbComp Packet) (read : Packet → Option Ready)
    (prepare : Ready → ProbComp Prepared) (worlds : ProbComp World)
    (body : Ready → Prepared → World → ProbComp Result)
    (decision : World → Ready → Result → Bool) :
    EvalDistEq
      (do let world ← worlds
          let packet ← packets
          match read packet with
          | none => pure false
          | some ready => do
            let prepared ← prepare ready
            decision world ready <$> body ready prepared world)
      (do let packet ← packets
          match read packet with
          | none => pure false
          | some ready => do
            let prepared ← prepare ready
            let world ← worlds
            decision world ready <$> body ready prepared world) := by
  let follow : World → Packet → ProbComp Bool := fun world packet =>
    match read packet with
    | none => pure false
    | some ready => do
      let prepared ← prepare ready
      decision world ready <$> body ready prepared world
  have swapped := OracleComp.EvalDistEq.bind_bind_swap worlds packets follow
  apply swapped.trans
  apply EvalDistEq.bind_right
  intro packet
  cases returned : read packet with
  | none =>
    simpa only [follow, returned] using
      (OracleComp.EvalDistEq.bind_const worlds (pure false : ProbComp Bool))
  | some ready =>
    simpa only [follow, returned] using
      (OracleComp.EvalDistEq.bind_bind_swap worlds (prepare ready)
        (fun world prepared => decision world ready <$> body ready prepared world))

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
variable (world : CellService.World) (stop : Direction → Nat)

/-- The original Boolean observation is false on startup None and otherwise uses the SAME public and complete upper result. -/
def observe (decision : CellService.World → RegistrationNativeExperiment.Public → A × U → Bool)
    (world : CellService.World) : Option (RegistrationNativeExperiment.Public × (A × U)) → Bool
  | none => false
  | some (publication, result) => decision world publication result

/-- Exact operational event map of the actual native startup, retaining full reached Native effects before its explicit upper-result observation. -/
theorem native_event_run (decision : CellService.World → RegistrationNativeExperiment.Public → A × U → Bool) :
    observe decision world <$> Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore world stop =
    (do let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
        match actual.val.1.ready with
        | none => pure false
        | some ready => do
          let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
          let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
            configuration ready.initial.created ready.initial.credential target prepared
          (fun result : (A × U) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK => decision world ready.initial.public result.1) <$>
            (simulateQ (CellService.impl setup.source world stop + CellService.coins)
              ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
                (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
                ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run
                  (upperBefore ready.initial.public))).run
                (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
                  (RegistrationNativeKemServerState.project ready.initial.state, previous))))) := by
  unfold Startup.native
  rw [map_bind]
  congr 1
  funext actual
  cases actual.val.1.ready with
  | none => rfl
  | some ready =>
    dsimp only
    simp only [map_bind, bind_pure_comp, Functor.map_map, observe]

/-- Reordering independent analysis draws preserves the original startup-first Boolean game, including its no-World-draw None branch. The actual body and all reached native effects remain unchanged. -/
theorem native_order (sample : ProbComp CellService.World)
    (decision : CellService.World → RegistrationNativeExperiment.Public → A × U → Bool) :
    EvalDistEq
      (do let selectedWorld ← sample
          observe decision selectedWorld <$>
            Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
              upper work upperBefore selectedWorld stop)
      (do let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
          match actual.val.1.ready with
          | none => pure false
          | some ready => do
            let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
            let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
              configuration ready.initial.created ready.initial.credential target prepared
            let selectedWorld ← sample
            (fun result : (A × U) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK => decision selectedWorld ready.initial.public result.1) <$>
              (simulateQ (CellService.impl setup.source selectedWorld stop + CellService.coins)
                ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
                  (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
                  ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run
                    (upperBefore ready.initial.public))).run
                  (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
                    (RegistrationNativeKemServerState.project ready.initial.state, previous))))) := by
  simp_rw [native_event_run]
  convert (optional_order
    (Startup.packet (n := n) configuration identityIndex identifier rng previous)
    (fun actual => actual.val.1.ready)
    (fun _ => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
    sample
    (fun ready prepared selectedWorld =>
      let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
        configuration ready.initial.created ready.initial.credential target prepared
      (simulateQ (CellService.impl setup.source selectedWorld stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
          ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run (upperBefore ready.initial.public))).run
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
            (RegistrationNativeKemServerState.project ready.initial.state, previous)))))
    (fun selectedWorld ready result => decision selectedWorld ready.initial.public result.1)) using 1
  · congr 1
    funext selectedWorld
    congr 1
    funext actual
    cases actual.val.1.ready with
    | none => rfl
    | some ready => dsimp only
  · congr 1
    funext actual
    cases actual.val.1.ready with
    | none => rfl
    | some ready => dsimp only

variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) A)
variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)

open Classical in
/-- EXACT original record event under its original coordinate selector, with all candidate/root/lineage/key gates. -/
noncomputable def record_event (coordinate : Direction × Nat) (world : CellService.World)
    (result : A × StateG CellService.Handle source KemSK) : Bool :=
  CellService.eventK setup.source world
    (fun point => RecordEvent.ok setup.source.crypto budget filter guess target winning point &&
      decide (RecordEvent.position setup.source.crypto budget point = some coordinate))
    (RecordEvent.span setup.source.crypto budget) RecordEvent.candidates
    (RecordEvent.position setup.source.crypto budget) result

omit material platform ed primitives [PublicWrapperPlatform.Allocator]
    [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
    [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto
    [AdapterServerConstructorPrimitive.Standard] in
/-- Pure exact original-HPoint identity; only the unused backend coordinate is omitted from the selectors. -/
theorem record_event_native (index : Fin (budget.accept + budget.finish)) (coordinate : Direction × Nat)
    (world : CellService.World)
    (point : RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.HPoint n source P KemSK A) :
    record_event (setup := setup) target filter guess winning coordinate world (point.1, point.2.1) =
    CellService.eventK setup.source world
      (fun result => RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.okAt setup.source.crypto budget
        filter guess target index winning result && decide
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.tposAt setup.source.crypto budget target index result = some coordinate))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.spanAt setup.source.crypto budget target index)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.candsAt budget target index)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.tposAt setup.source.crypto budget target index) point := rfl

/-- The literal original probed record game is the SAME startup/reference event, with the original probe eliminated before CTX routing. No stopped work, nonce condition, event replacement or caller compiler certificate is used. -/
theorem record_game (index : Fin (budget.accept + budget.finish)) (sample : ProbComp CellService.World)
    (coordinate : Direction × Nat) :
    EvalDistEq
      (do let selectedWorld ← sample
          observe (fun selectedWorld _ result => record_event (setup := setup) target filter guess winning coordinate selectedWorld result)
            selectedWorld <$>
            Startup.native (n := n) configuration target index.val identityIndex identifier rng previous
              (fun publication => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
                RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
                publication.serverKeyId bounds (some target.2.val))
              adversary (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
              selectedWorld stop)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt (n := n)
        configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
        sample stop (fun point => decide
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.tposAt setup.source.crypto budget target index point = some coordinate))) := by
  have order := native_order (n := n) (configuration := configuration) (target := target) (rootIndex := index.val)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous) (stop := stop)
    (upper := fun publication => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
      publication.serverKeyId bounds (some target.2.val))
    (work := adversary) (upperBefore := fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
    (sample := sample)
    (decision := fun selectedWorld _ result => record_event (setup := setup) target filter guess winning coordinate selectedWorld result)
  apply order.trans
  apply EvalDistEq.of_evalDist_eq
  congr 1
  unfold RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt
  simp only [Startup.packet]
  congr 1
  funext actual
  cases actual.val.1.ready with
  | none => rfl
  | some ready =>
    dsimp only
    congr 1
    funext prepared
    rw [CellService.targetProbe_game]
    congr 1
    funext selectedWorld
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient,
      RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run,
      simulateQ_map, Functor.map_map]
    rfl

/-- The SAME UNSTOPPED probed atDepth game at stage=depth, including BOTH directions and zero, is exactly the original record event reference at stopFrom. No handle nonce-stop is inserted. -/
theorem record_atDepth (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat) :
    EvalDistEq
      (do let selectedWorld ← CellService.cells (fun other => if other = direction then depth + 1 else 1)
          observe (fun selectedWorld _ result => record_event (setup := setup) target filter guess winning
            (direction, depth) selectedWorld result) selectedWorld <$>
            Startup.native (n := n) configuration target index.val identityIndex identifier rng previous
              (fun publication => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
                RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
                publication.serverKeyId bounds (some target.2.val))
              adversary (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
              selectedWorld (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth))
      (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n)
        configuration identityIndex identifier rng bounds adversary budget filter guess previous target index
        direction depth depth winning) := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth] using
    (record_game (n := n) (configuration := configuration) (target := target)
      (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
      (bounds := bounds) (adversary := adversary) (filter := filter) (guess := guess) (winning := winning)
      (stop := RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth)
      (index := index) (sample := CellService.cells (fun other => if other = direction then depth + 1 else 1))
      (coordinate := (direction, depth)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.observe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_event_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_event_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_order

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_atDepth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_atDepth

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_event_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH,
  map_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_order includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_event_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.eventK,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.span,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.candidates,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_event]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_game includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.native_order,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_game,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_atDepth includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.record_game]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordGame.observe excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret]
