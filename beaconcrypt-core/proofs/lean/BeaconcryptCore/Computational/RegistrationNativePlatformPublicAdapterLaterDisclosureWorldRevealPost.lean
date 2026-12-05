-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache
/-! The actual adaptive World post phase and the physical archival post interpreter share their terminal coin/hash backend. The projection keeps the actual auxiliary state, KEM pool, persistent platform and complete physical World image, including the incoming BLAKE2b cache. Protocol owners and the administrative counter use the existing SDK backend projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal
open RegistrationNativePlatformSdkReification (Backend worldBackend)
open RegistrationNativePlatformPublicAdapterArchivalPost (Spec)
variable {n : Nat} {I KemSK P Reader Response Out : Type} {base : OracleSpec I}

/-- The physical terminal backend image; no cache or private source state is initialized here. -/
def postBackend (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (previous : P) (world : PqxdhRecordLiftWorld.State n) : Backend n KemSK × P :=
  (⟨auxiliary, pool, worldBackend world⟩, previous)

/-- The terminal shared BLAKE2b cache is preserved exactly by the physical backend image. -/
theorem postBackend_cache (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (previous : P) (world : PqxdhRecordLiftWorld.State n) :
    (postBackend auxiliary pool previous world).1.world.primitive.2 = world.primitive.2 := rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)

/-- Each actual post request retains the same reply and full physical backend image, at arbitrary incoming cache and private source coordinates. -/
theorem post_query (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (previous : P) (query : Spec.Domain) (world : PqxdhRecordLiftWorld.State n) :
    Prod.map id (postBackend auxiliary pool previous) <$>
      (simulateQ (PqxdhRecordLiftWorld.handler setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac query)).run world =
    (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins query).run (postBackend auxiliary pool previous world) := by
  cases query with
  | inl coin =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld,
      PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, PqxdhRecordLiftWorld.handler,
      RegistrationNativePlatformPublicAdapterArchivalPost.interpreter,
      RegistrationNativePlatformPublicAdapterArchivalPost.effects,
      RegistrationNativePlatformPublicAdapterEffectPhysical.leaf,
      RegistrationNativePlatformSdkReification.backendLeaf,
      RegistrationNativePlatformMldsaProgram.lift_coins,
      PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.chargeEffect,
      PqxdhRecordLiftInterface.effectKind, PqxdhRecordLiftWorld.sampled,
      StateT.run, bind_pure_comp, Functor.map_map, postBackend]
    dsimp only [Prod.map, postBackend, worldBackend, id_eq]
    simp only [StateT.lift, bind_pure_comp, Functor.map_map]
    congr 1
    funext result
    congr 3
    congr 2
    congr 1
    funext kind
    cases kind <;> simp
  | inr query => cases query with
    | hmac key message =>
      change Prod.map id (postBackend auxiliary pool previous) <$>
        (pure (setup.hmac.eval key message, world) : ProbComp _) = _
      rw [map_pure]
      rfl
    | hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld,
        PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, PqxdhRecordLiftWorld.handler,
        RegistrationNativePlatformPublicAdapterArchivalPost.interpreter,
        RegistrationNativePlatformPublicAdapterArchivalPost.effects,
        RegistrationNativePlatformPublicAdapterEffectPhysical.leaf,
        RegistrationNativePlatformSdkReification.backendLeaf,
        RegistrationNativePlatformMldsaProgram.lift_coins,
        PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.chargeEffect,
        PqxdhRecordLiftInterface.effectKind, PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled,
        StateT.run, bind_pure_comp, Functor.map_map, postBackend]
      dsimp only [Prod.map, postBackend, worldBackend, id_eq]
      simp only [StateT.lift, bind_pure_comp, Functor.map_map]
      congr 1
      funext result
      congr 3
      congr 2
      congr 1
      funext kind
      cases kind <;> simp

/-- Every adaptive post continuation runs the same actual source post interpreter from the terminal backend image; the full reply and backend are retained together. -/
theorem post_program (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (previous : P) (work : OracleComp Spec Out) (world : PqxdhRecordLiftWorld.State n) :
    Prod.map id (postBackend auxiliary pool previous) <$>
      (simulateQ (PqxdhRecordLiftWorld.handler setup codec route)
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac) work)).run world =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins) work).run (postBackend auxiliary pool previous world) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (postBackend auxiliary pool previous)
    (post_query setup checks representation created codec route auxiliary pool previous) work world

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_program
