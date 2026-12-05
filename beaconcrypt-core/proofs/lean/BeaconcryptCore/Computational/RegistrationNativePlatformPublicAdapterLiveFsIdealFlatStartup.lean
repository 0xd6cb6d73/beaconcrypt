-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady

/-! Ambient startup sampling leaves both actual lower random states unchanged. The original constructor packet, its own successful Ready, one preparation and one directional World can therefore precede the same counted record continuation. None remains explicit and performs no preparation or World draw. Only the original returned result is compared after probing. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun (R)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (randomCtx R_flat random_sample)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- Pure returned values require no lower query or state change. -/
theorem R_pure (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) {A : Type} (value : A) :
    R decode crypto (pure value) = pure value := by
  rw [R_flat]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- A pure result map commutes with the original endpoint erasures. -/
theorem R_map (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) {A B : Type}
    (f : A → B) (program : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) :
    R decode crypto (f <$> program) = f <$> R decode crypto program := by
  rw [R_flat, R_flat]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

/-- Every real ambient sample precedes the continuation with the same initial reduction and receive states. -/
theorem R_sample_bind (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) {A B : Type}
    (sample : ProbComp A) (next : A → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B) :
    R decode crypto (Sampling.sample sample >>= next) = sample >>= fun value => R decode crypto (next value) := by
  rw [R_flat]
  simp only [simulateQ_bind, StateT.run_bind, random_sample, bind_map_left, map_bind]
  exact bind_congr (fun value => (R_flat decode crypto (next value)).symm)

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (runReady ready_flat ready_hoist ready_stored)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst ledgerGWith)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

abbrev RecordResult (source : RegistrationNativeMldsa.Source) (KemSK A : Type) :=
  Option ((RegistrationNativeExperiment.Public × (A × StateG CellService.Handle source KemSK)) × CellService.World)

/-- An absent constructor result has no test; each present result retains only its supplied bit. -/
def StoredResult {source : RegistrationNativeMldsa.Source} {KemSK A : Type}
    (bit : Bool) (result : RecordResult source KemSK A) : Prop :=
  match result with
  | none => True
  | some packet => RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.Stored bit packet.1.2.2.ledger.ledger

private theorem map_result {J X Y : Type} {spec : OracleSpec J}
    (f : X → Y) (work : OracleComp spec X) (result : Y)
    (reached : result ∈ support (f <$> work)) :
    ∃ actual ∈ support work, f actual = result := by
  simpa only [support_map, Set.mem_image] using reached

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error A : Type} {base : OracleSpec I}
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
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (rootIndex : Nat)
variable (previous : P) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
variable (direction : Direction) (depth : Nat)

/-- The same actual successful Ready and preparation use their original sourceRuntime and publication. -/
noncomputable def slotRun (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (world : CellService.World) (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    ProbComp (RecordResult source KemSK A × Bool) :=
  let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
    configuration ready.initial.created ready.initial.credential target prepared
  (fun result => (some ((ready.initial.public, result.1),
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate direction depth world), result.2)) <$>
    runReady cfg rootIndex target world (stopFrom direction depth) direction depth draw
      ready.initial.public.serverKeyId bounds (adversary ready.initial.public) previous ready

/-- Erasing only escape recovers the original supplied-Ready continuation's complete result marginal. -/
theorem slot_flat (world : CellService.World)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    R RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode setup.source.crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotReadyRun (n := n)
        configuration target rootIndex previous
        (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordUpper (setup := setup) target bounds)
        adversary (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH)
        direction depth world ready prepared) =
      Prod.fst <$> slotRun configuration target rootIndex previous bounds adversary direction depth
        PqxdhDeploymentSecrecy.drawBit world ready prepared := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotReadyRun
  rw [R_map]
  have localRun := ready_flat
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared)
    rootIndex target world (stopFrom direction depth) direction depth
    PqxdhDeploymentSecrecy.drawBit ready.initial.public.serverKeyId bounds
    (adversary ready.initial.public) previous ready
  simpa only [slotRun, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordUpper,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith_drawBit] using congrArg
    (fun work => (fun result => some ((ready.initial.public, result),
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate direction depth world)) <$> work) localRun

/-- The same original result wrapper preserves the internally proved fair-bit hoist. -/
theorem slot_hoist (world : CellService.World)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    slotRun configuration target rootIndex previous bounds adversary direction depth
      PqxdhDeploymentSecrecy.drawBit world ready prepared =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        slotRun configuration target rootIndex previous bounds adversary direction depth
          (drawConst bit) world ready prepared) := by
  have localRun := ready_hoist
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared)
    rootIndex target world (stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds (adversary ready.initial.public) previous ready
  have mapped := localRun.bind_left (fun result => pure
    (some ((ready.initial.public, result.1),
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate direction depth world), result.2))
  simpa only [slotRun, bind_pure_comp, map_bind] using mapped

/-- The complete original supplied-Ready result wrapper retains the internally initialized stored bit. -/
theorem slot_stored (bit : Bool) (world : CellService.World)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (result : RecordResult source KemSK A × Bool)
    (reached : result ∈ support (slotRun configuration target rootIndex previous bounds adversary direction depth
      (drawConst bit) world ready prepared)) : StoredResult bit result.1 := by
  obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
  exact ready_stored
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared)
    rootIndex target world (stopFrom direction depth) direction depth bit ready.initial.public.serverKeyId
    bounds (adversary ready.initial.public) previous ready actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_sample_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_sample_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.StoredResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.StoredResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_hoist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_stored

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_pure includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_map includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_sample_bind includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.random_sample, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_flat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.StoredResult excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_flat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_flat, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_hoist includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_hoist]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.ready_stored]
