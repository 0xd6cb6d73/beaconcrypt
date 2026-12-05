-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication
/-! The exact source World capability installs a completed known kernel into a genuine vacant Server peer entry. All private role slots, histories, counters and platform state stay in the original action; no fabricated postkernel or whole-source equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInstall
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix (Local)
variable {n : Nat}
private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl

local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)

/-- A literal known-kernel installation succeeds exactly at the actual initialized vacant entry. -/
theorem server (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : ratchet.concrete.ConcreteRatchetKernel) (before : Local (n := n))
    (selected : PqxdhRecordLiftWorld.Server) (found : before.world.1.server = some selected)
    (vacant : selected.records.server.peers key = none) :
    ∃ after, (RegistrationNativePlatformServerCompletion.capability coins (.installServer key binding (.known kernel))).run before =
      pure (true, after) ∧ after.world.1.owners = before.world.1.owners ∧
      after.world.1.seeds = before.world.1.seeds ∧ after.world.1.used = before.world.1.used ∧
      ∃ current, after.world.1.server = some current ∧
        current.records.server.peers key = some ⟨binding.identity, kernel, binding.associatedArray selected.records.server.identity⟩ := by
  unfold RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformServerCompletion.liftNative
    RegistrationWorldServerCompletion.capability PqxdhRecordLiftWorld.effects PqxdhRecordLiftWorld.capability

  dsimp only [StateT.run, PqxdhRecordLiftWorld.chargeEffect]
  simp only [PqxdhRecordLiftWorld.installServer, StateT.run, found, vacant, PqxdhRecordLiftWorld.Unused, and_self, ite_true,
    PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed, pure_apply,
    pure_bind, map_pure, simulateQ_pure]
  refine ⟨_, rfl, rfl, rfl, rfl, _, rfl, ?_⟩
  exact Function.update_self key _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInstall.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInstall.server
