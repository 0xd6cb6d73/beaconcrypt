-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInitial

/-! Initial Server and Beacon work shares the original first directional chain step. The opaque material replaces only the native material payload; root-reference rejection, both complementary counters and both chain handles stay unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RawCtxSelectedMessageKey (Slot interpret)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)

/-- The literal source post-first-step counters and handles, with empty opaque material slots. -/
def postBirth (beacon : Bool) (nextFirst second : ChainH) : RustM Kernel :=
  if beacon then RefinedRatchet.from_counters Slot 0#u64 1#u64 second nextFirst
  else RefinedRatchet.from_counters Slot 1#u64 0#u64 nextFirst second

/-- Initial material interpretation preserves both role-specific counters and every chain handle. -/
theorem post_birth_source (key : RootOutput) (beacon : Bool) (nextFirst second : ChainH) :
    projectKernel key <$> postBirth beacon nextFirst second =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.postBirthH beacon nextFirst second := by
  cases beacon <;> exact (RawCtxMaterialInterpretation.from_counters_map (interpret key) _ _ _ _).symm

/-- The actual root-reference selector and first-chain step are retained before either initial seal or opening. -/
noncomputable def prepareBirth (source : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (rootHandle : CellService.Handle) : OracleComp (Spec + unifSpec) (Option (RustM Kernel × Slot)) :=
  match RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH source rootHandle with
  | none => pure none
  | some (first, second) => do
      let (nextFirst, material) ← step first
      pure (some (postBirth beacon nextFirst second, material))

/-- For every eager directional world the full birth result projects to the literal handle source. -/
theorem prepare_birth_source (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (target : Nat) (beacon : Bool)
    (rootHandle : CellService.Handle) :
    Option.map (fun result =>
      (projectKernel (CellService.keyAt source world (direction, target)) <$> result.1,
       interpret (CellService.keyAt source world (direction, target)) result.2)) <$>
      simulateQ (implementation source world stop direction target + CellService.coins)
        (prepareBirth source beacon rootHandle) =
      simulateQ (CellService.impl source world stop + CellService.coins)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareBirthH source beacon rootHandle) := by
  cases chains : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH source rootHandle <;>
    simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareBirthH, chains,
      simulateQ_pure, map_pure]
  all_goals simp only [Option.map_none, bind_pure_comp, simulateQ_map, Functor.map_map]
  rw [← step_exact source world stop direction target]
  simp only [Functor.map_map, Option.map_some, Prod.map_def, id_eq, post_birth_source]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.postBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.postBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.post_birth_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.post_birth_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepareBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepareBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepare_birth_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepare_birth_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepareBirth includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepare_birth_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareBirthH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.post_birth_source]
