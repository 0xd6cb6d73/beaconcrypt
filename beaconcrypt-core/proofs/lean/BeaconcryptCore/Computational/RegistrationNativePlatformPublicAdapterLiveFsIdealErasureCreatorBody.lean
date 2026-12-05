-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCreatorRun
/-! The actual Create callback is the same original owner program and reached-state rejoin. Its canonical law supplies the environment and owner associations internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native State Env envPart withEnv maskNative)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- The actual callback runs the original owner program once and rejoins its real reached state. -/
theorem actual_create_run (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create
      setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before =
      let started := maskNative before.1.1
      let environment := envPart started.server.world
      (fun result => (result.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin result.1.2 environment result.2)) <$>
        (simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
            setup checks representation created selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
            (n := n) (source := source) setup edPin mlPin keyId started.beacons)).run
          ((started, before.1.2), before.2) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beacon_work_run]
  dsimp only
  change (do
      let result ← ((fun actual => (actual, envPart (maskNative before.1.1).server.world)) <$>
        simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
            setup checks representation created selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
            (n := n) (source := source) setup edPin mlPin keyId (maskNative before.1.1).beacons)).run
          ((maskNative before.1.1, before.1.2), before.2)
      pure (result.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin result.1.1.2 result.1.2 result.2)) = _
  simp only [StateT.run_map, bind_pure_comp, Functor.map_map]

/-- The actual Create callback has the original reply and full canonical reached state at every site and entering state. -/
theorem create_word_view (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create
          setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before =
      (erasedCreate (source := source) setup selected pairs publicKey challenge edPin mlPin keyId direction position).run
        (slotView direction position before) := by
  rw [actual_create_run]
  dsimp only
  rw [create_original_program_run]
  simp only [Functor.map_map]
  exact create_generation_join_view setup selected pairs publicKey challenge checks representation created
    edPin mlPin keyId direction position before

#guard_full_output_values create_word_view includes [actual_create_run, create_generation_join_view]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_create_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_create_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_word_view
