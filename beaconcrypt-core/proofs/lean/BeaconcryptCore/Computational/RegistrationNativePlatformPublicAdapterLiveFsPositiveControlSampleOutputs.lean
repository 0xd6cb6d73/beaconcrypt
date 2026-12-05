-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsLow
import BeaconcryptCore.Computational.PqxdhRecordLiftWorld
/-! Actual first-phase sampling retains the original output law while carrying all native accounting, provider, cache and reached-state effects. Projected support is used only to obtain a preimage with its complete actual state, never to replace that state with a pure one. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)

/-- The actual coin embedding has its original output law in every cell world and stop schedule. -/
theorem coins_eval_world {A : Type} (source : FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (work : ProbComp A) :
    simulateQ (CellService.impl source world stop + CellService.coins)
      (simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins work) = work :=
  (onlyCoins_interpret _ (coins_only work) (CellService.impl source world stop)
    (CellService.impl source (CellService.ofRoot source (List.Vector.replicate 32 0)) (fun _ => 0))
    CellService.coins).trans
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins_eval source (List.Vector.replicate 32 0) work)

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- Projecting only the returned value of actual counted H sampling gives the original sampler. -/
theorem sampled_output {n : Nat} {A : Type} (crypto : FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (work : ProbComp A) (before : WorldH n) :
    Prod.fst <$> simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((sampledH work).run before) = work := by
  simp only [sampledH, StateT.run, bind_pure_comp, simulateQ_map, coins_eval_world, Functor.map_map]
  exact PqxdhRecordLiftWorld.countCoin_forget work _

/-- Effect charging does not change the original output law of a uniform World query. -/
theorem effects_coin_output {n : Nat} (crypto : FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (coin : unifSpec.Domain) (before : WorldH n) :
    Prod.fst <$> simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((effectsH (.inl coin)).run before) = (unifSpec.query coin : ProbComp _) :=
  sampled_output crypto world stop _ _

/-- The actual trusted constructor coin leaf returns the original coin, retaining all native masks and effects. -/
theorem trusted_coin_output {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base)
    (world : CellService.World) (stop : Direction → Nat) (coin : unifSpec.Domain) (before : StateH n source P KemSK) :
    Prod.fst <$> simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge (.inl (.inl coin))).run before) = (unifSpec.query coin : ProbComp _) := by
  simp only [trustedCreateH, finishNativeH, worldWorkH, nativeWorkH, StateT.run,
    simulateQ_map, Functor.map_map]
  exact effects_coin_output cfg.setup.source world stop coin _

/-- A full sampler through actual trusted coin callbacks keeps its original output law and actual hidden poststate. -/
theorem trusted_sample_output {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type}
    {base : OracleSpec I} [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (world : CellService.World) (stop : Direction → Nat)
    (work : ProbComp A) (before : StateH n source P KemSK) :
    Prod.fst <$> simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (fun coin => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
        cfg.pairs cfg.publicKey cfg.challenge (.inl (.inl coin))) work).run before) = work := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.StateT_run'_simulateQ_eq_self _
    (fun coin state => trusted_coin_output cfg world stop coin state) work before

/-- Every original supported sampler value has a full actual trusted-callback poststate preimage. -/
theorem trusted_sample_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type}
    {base : OracleSpec I} [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (world : CellService.World) (stop : Direction → Nat)
    (work : ProbComp A) (before : StateH n source P KemSK) (value : A) (supported : value ∈ support work) :
    ∃ after, (value, after) ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (fun coin => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
        cfg.pairs cfg.publicKey cfg.challenge (.inl (.inl coin))) work).run before)) := by
  have projected : value ∈ support (Prod.fst <$> simulateQ
      (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (fun coin => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
        cfg.pairs cfg.publicKey cfg.challenge (.inl (.inl coin))) work).run before)) := by
    simpa only [trusted_sample_output] using supported
  obtain ⟨⟨reply, after⟩, reached, same⟩ := OracleComp.mem_support_map_peel Prod.fst _ projected
  exact ⟨after, same.symm ▸ reached⟩

/-- Any chosen original identity seed has a supported actual trusted sampling poststate in every cell world. -/
theorem trusted_seed_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (world : CellService.World) (stop : Direction → Nat)
    (before : StateH n source P KemSK) (seed : RootOutput) :
    ∃ after, (seed, after) ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (fun coin => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
        cfg.pairs cfg.publicKey cfg.challenge (.inl (.inl coin))) PqxdhJointIdentity.sampleSeed).run before)) :=
  trusted_sample_supported cfg world stop PqxdhJointIdentity.sampleSeed before seed (mem_support_uniformSample RootOutput)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coins_eval_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.coins_eval_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effects_coin_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effects_coin_output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_coin_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_coin_output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_sample_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_sample_output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_sample_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_sample_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_seed_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_seed_supported
