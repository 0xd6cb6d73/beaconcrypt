-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldRevealFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldRevealPost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldRevealSource
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Local reveal, actual physical handoff and adaptive post-service correspondence for archival later disclosure. The post statements run on the same guarded World used by the known client and retain its terminal physical backend image. The global initialized World-to-physical-source first phase is a separate pending transport; no whole-run correspondence premise is introduced here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal
open RegistrationNativePlatformPublicAdapterArchivalPost (Spec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram (postWorld)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow (worldImpl worldImpl_effects)
variable {n : Nat} {I KemSK P Reader Response Out : Type} {base : OracleSpec I}

/-- The actual guarded World and direct World handler coincide on each post query, including public HMAC. -/
theorem post_guarded_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (selected : Spec.Domain) :
    simulateQ (worldImpl setup codec route) (postWorld (n := n) setup.hmac selected) =
      simulateQ (PqxdhRecordLiftWorld.handler setup codec route) (postWorld setup.hmac selected) := by
  cases selected with
  | inl coin =>
    simp only [postWorld, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, worldImpl_effects]
    rfl
  | inr selected => cases selected with
    | hmac key message => simp only [postWorld, simulateQ_pure]
    | hash bytes =>
      simp only [postWorld, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, worldImpl_effects]
      rfl

/-- An arbitrary adaptive post continuation sees the same full World state under the actual guarded and direct interpreters. -/
theorem post_guarded (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp Spec Out) :
    simulateQ (worldImpl setup codec route) (simulateQ (postWorld (n := n) setup.hmac) work) =
      simulateQ (PqxdhRecordLiftWorld.handler setup codec route) (simulateQ (postWorld setup.hmac) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, post_guarded_query, ih]

/-- The guarded World client's full adaptive post phase is the actual source post service from its terminal backend image. -/
theorem post_guarded_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (previous : P) (work : OracleComp Spec Out) (world : PqxdhRecordLiftWorld.State n) :
    Prod.map id (postBackend auxiliary pool previous) <$>
      (simulateQ (worldImpl setup codec route) (simulateQ (postWorld setup.hmac) work)).run world =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
        RegistrationNativePlatformMldsaProgram.coins) work).run (postBackend auxiliary pool previous world) := by
  rw [post_guarded]
  exact post_program setup checks representation created codec route auxiliary pool previous work world

/-- The concrete terminal backend image keeps precisely the incoming shared BLAKE2b cache. -/
theorem post_cache (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (previous : P) (world : PqxdhRecordLiftWorld.State n) :
    (postBackend auxiliary pool previous world).1.world.primitive.2 = world.primitive.2 := rfl


/-- A post hash reads the very same incoming cache entry as the protocol's shared BLAKE2b service. -/
theorem post_hash_reply (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (bytes : Pqxdh.Bytes) (world : PqxdhRecordLiftWorld.State n) :
    Prod.fst <$> (simulateQ (worldImpl setup codec route)
      (postWorld setup.hmac (.inr (.hash bytes)))).run world =
      Prod.fst <$> (CtxRomAuth.ctxRandomOracle ((), bytes)).run world.primitive.2 := by
  rw [post_guarded_query]
  have erased := congrArg (fun computation => Prod.fst <$> computation)
    (RegistrationNativePlatformPublicAdapterArchivalPostCache.counted_reply
      ((CtxRomAuth.ctxRandomOracle ((), bytes)).run world.primitive.2) world.primitive.1.uniform)
  simpa only [postWorld, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query,
    PqxdhRecordLiftWorld.handler, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.chargeEffect,
    PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map] using erased

/-- A previously hashed transcript is returned by the adaptive post phase directly from the actual terminal cache. -/
theorem post_hash_hit (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (bytes : Pqxdh.Bytes) (world : PqxdhRecordLiftWorld.State n) (digest : CtxRomAuth.CtxDigest)
    (cached : world.primitive.2 ((), bytes) = some digest) :
    Prod.fst <$> (simulateQ (worldImpl setup codec route)
      (postWorld setup.hmac (.inr (.hash bytes)))).run world = pure digest := by
  rw [post_hash_reply]
  rw [QueryImpl.withCaching_run_some uniformSampleImpl cached]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_cache

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_guarded_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost.interpreter, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld, BeaconcryptCore.Computational.RegistrationNativePlatformSdkReification.worldBackend]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.source_handoff includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.complete]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_view includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.fields_current]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_hash_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_hash_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_hash_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.post_hash_hit
