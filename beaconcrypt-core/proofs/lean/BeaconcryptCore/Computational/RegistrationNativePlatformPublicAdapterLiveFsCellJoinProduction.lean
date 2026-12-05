-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
/-! The production world sampler owns exactly one uniform root draw. The accepted final target probe is the same keyed event of the unchanged work at stop zero. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
/-- Production probing retains the exact keyed event and the sole root sample. -/
theorem production_probe {Value : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (work : OracleComp (CellService.Spec + unifSpec) Value) (ok : Value → Bool)
    (span : Direction → Value → Nat) (cands : Value → List RootOutput)
    (tpos : Value → Option (Direction × Nat)) :
    CellService.game source (CellService.production source) CellService.coins
      (CellService.targetProbe tpos work) (fun _ => 0) (CellService.okTarget ok cands)
      (fun direction probed => span direction probed.1) (fun probed => cands probed.1) =
    (($ᵗ RootOutput) >>= fun root => CellService.eventK source (CellService.ofRoot source root)
      ok span cands tpos <$> simulateQ (CellService.worldZero source root) work) := by
  rw [CellService.targetProbe_game, CellService.production_ofRoot, bind_map_left]
  rfl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.production_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.production_probe
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
