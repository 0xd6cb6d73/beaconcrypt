-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup

/-! The original optional constructor packet precedes its own single preparation and independent directional World. The real first-test coin remains inside every fixed-bit continuation. Exact result-distribution flattening, fair-bit hoisting and the stored-bit invariant connect this actual startup to the original record ideal and its result-only probing suffix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun (R)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup
  (RecordResult StoredResult slotRun slot_flat slot_hoist slot_stored R_sample_bind R_pure)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

/-- Read the actual final client's first-phase stored test bit, retaining constructor absence. -/
def testBit {source : RegistrationNativeMldsa.Source} {KemSK A : Type}
    (result : RecordResult source KemSK A × Bool) : Option Bool :=
  result.1.bind (fun packet => packet.1.2.2.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit)

private theorem hoist_sample {X Y : Type} (sample : ProbComp X) (lazy : X → ProbComp Y)
    (fixed : Bool → X → ProbComp Y)
    (localLaw : ∀ value, lazy value =ᵈ (($ᵗ Bool : ProbComp Bool) >>= fun bit => fixed bit value)) :
    (sample >>= lazy) =ᵈ (($ᵗ Bool : ProbComp Bool) >>= fun bit => sample >>= fixed bit) := by
  refine (OracleComp.EvalDistEq.bind_congr_of_support sample (fun value _ => localLaw value)).trans ?_
  exact OracleComp.EvalDistEq.bind_bind_swap sample ($ᵗ Bool) (fun value bit => fixed bit value)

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
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)

/-- Literal original constructor startup; None makes no preparation or World draw. -/
noncomputable def runWith (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) :
    ProbComp (RecordResult source KemSK A × Bool) := do
  let actual ← Startup.packet (n := n) configuration identityIndex identifier rng previous
  match actual.val.1.ready with
  | none => pure (none, false)
  | some ready => do
      let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
      let world ← RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotWorld direction depth
      slotRun configuration target index.val previous bounds adversary direction depth draw world ready prepared

/-- The complete original record result equals the escape erasure of the same actually initialized counted run. -/
theorem run_flat :
    R RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode setup.source.crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun (n := n)
        configuration target identityIndex identifier rng previous bounds adversary index direction depth false) =
      Prod.fst <$> runWith (n := n) configuration target identityIndex identifier rng previous bounds adversary
        index direction depth PqxdhDeploymentSecrecy.drawBit := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRunOf runWith
  rw [R_sample_bind, map_bind]
  apply bind_congr
  intro actual
  cases phase : actual.val.1.ready with
  | none => simp only [R_pure, map_pure]
  | some ready =>
      rw [R_sample_bind, map_bind]
      apply bind_congr
      intro prepared
      rw [R_sample_bind, map_bind]
      apply bind_congr
      intro world
      exact slot_flat configuration target index.val previous bounds adversary direction depth world ready prepared

/-- The unused fair bit moves before every actual startup branch without conditioning on successful construction. -/
theorem run_hoist :
    runWith (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth
      PqxdhDeploymentSecrecy.drawBit =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        runWith (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth
          (drawConst bit)) := by
  unfold runWith
  apply hoist_sample
  intro actual
  cases phase : actual.val.1.ready with
  | none => exact (OracleComp.EvalDistEq.bind_const ($ᵗ Bool) (pure (none, false) : ProbComp _)).symm
  | some ready =>
      apply hoist_sample
      intro prepared
      apply hoist_sample
      intro world
      exact slot_hoist configuration target index.val previous bounds adversary direction depth world ready prepared

/-- Every supported complete fixed-bit startup run retains the supplied bit in its actual optional final client. -/
theorem run_stored (bit : Bool) (result : RecordResult source KemSK A × Bool)
    (reached : result ∈ support (runWith (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth (drawConst bit))) : StoredResult bit result.1 := by
  unfold runWith at reached
  simp only [support_bind, Set.mem_iUnion, exists_prop] at reached
  obtain ⟨actual, _, reached⟩ := reached
  cases phase : actual.val.1.ready with
  | none =>
      simp only [phase, support_pure, Set.mem_singleton_iff] at reached
      subst result
      trivial
  | some ready =>
      simp only [phase, support_bind, Set.mem_iUnion, exists_prop] at reached
      obtain ⟨prepared, _, world, _, called⟩ := reached
      exact slot_stored configuration target index.val previous bounds adversary direction depth
        bit world ready prepared result called

/-- The literal original random record ideal, including its unchanged original result-dependent candidate probes. -/
noncomputable def idealLazy : ProbComp (RecordResult source KemSK A) :=
  R RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode setup.source.crypto
    (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing
      (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun (n := n) configuration target
        identityIndex identifier rng previous bounds adversary index direction depth false)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxCands target index))

/-- The actual fixed-bit record ideal retains its original coin and records the sticky escape result. -/
noncomputable def idealRun (bit : Bool) : ProbComp (RecordResult source KemSK A × Bool) :=
  runWith (n := n) configuration target identityIndex identifier rng previous bounds adversary
    index direction depth (drawConst bit)

/-- The permitted pure-post variant uses only the exact original result-marginal probing law. -/
theorem record_flat :
    idealLazy (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth =ᵈ
      Prod.fst <$> runWith (n := n) configuration target identityIndex identifier rng previous bounds adversary
        index direction depth PqxdhDeploymentSecrecy.drawBit := by
  unfold idealLazy
  rw [← run_flat (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth]
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_probing
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode setup.source.crypto _ _

/-- The literal original record ideal is exactly the result erasure of a fair bit followed by its actual fixed-bit run. -/
theorem ideal_hoist :
    idealLazy (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth =ᵈ
      Prod.fst <$> (($ᵗ Bool : ProbComp Bool) >>= idealRun (n := n) configuration target
        identityIndex identifier rng previous bounds adversary index direction depth) := by
  have hoisted := (run_hoist (n := n) configuration target identityIndex identifier rng previous
    bounds adversary index direction depth).bind_left (fun result => pure result.1)
  simp only [bind_pure_comp, map_bind] at hoisted
  simpa only [idealRun, map_bind] using
    (record_flat (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth).trans hoisted

/-- Every present stored test bit in the actual fixed-bit ideal is the supplied bit. -/
theorem bit_stored (bit : Bool) (result : RecordResult source KemSK A × Bool)
    (reached : result ∈ support (idealRun (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth bit)) (tested : testBit result ≠ none) :
    testBit result = some bit := by
  have held := run_stored (n := n) configuration target identityIndex identifier rng previous bounds adversary
    index direction depth bit result reached
  cases optional : result.1 with
  | none => exact (tested (by simp only [testBit, optional, Option.bind_none])).elim
  | some packet =>
      have stored : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.Stored bit
          packet.1.2.2.ledger.ledger := by
        simpa only [StoredResult, optional] using held
      cases phase : packet.1.2.2.ledger.ledger.test with
      | none => exact (tested (by simp only [testBit, optional, Option.bind_some, phase, Option.map_none])).elim
      | some session =>
          have same := stored session phase
          simp only [testBit, optional, Option.bind_some, phase, Option.map_some, same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_hoist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.record_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.record_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.ideal_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.ideal_hoist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.bit_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.bit_stored

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.slotWorld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_flat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.R_sample_bind, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_flat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_hoist includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_hoist]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slot_stored]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.R, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxCands]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.record_flat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.R_probing, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_flat]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.ideal_hoist includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.record_flat, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_hoist]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.bit_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.run_stored, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.testBit]
