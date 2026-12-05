-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownStartup
/-! Local startup-coin comparison for the actual World startup syntax. Both interpretations use the same literal coin samples and private Server installation. Only the extra EnvEffects coin-effect ledger is projected; uniform draws, caches and every successful reached World coordinate remain exact. No failed startup World is reconstructed from none. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow (worldImpl map_run_allowed worldImpl_effects)
open RegistrationWorldCoinCompiler (eraseCoin nativeCoin)
variable {n : Nat} {I KemSK Reader Response A : Type} {base : OracleSpec I}

/-- Startup can request a private Server installation or a literal coin, and no protocol/record capability. -/
def StartupQuery : (WorldSpec n).Domain → Prop
  | .inl _ => True
  | .inr (.inl (.inl _)) => True
  | _ => False

/-- Analysis interpretation of the same actual World syntax, using native sampled coins. Other queries retain the original World interpretation. -/
noncomputable def nativeStartup (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT (PqxdhRecordLiftWorld.State n) ProbComp)
  | .inr (.inl (.inl coin)) => nativeCoin coin
  | query => worldImpl setup codec route query

/-- Each reached startup leaf preserves the complete projected World, not just a reply marginal. -/
theorem startup_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (allowed : StartupQuery query) (world : PqxdhRecordLiftWorld.State n) :
    Prod.map id eraseCoin <$> (worldImpl setup codec route query).run world =
      (nativeStartup setup codec route query).run (eraseCoin world) := by
  rcases query with created | (effect | record)
  · change Prod.map id eraseCoin <$> (PqxdhRecordLiftWorld.initializeServer created).run world =
      (PqxdhRecordLiftWorld.initializeServer created).run (eraseCoin world)
    cases found : world.server <;>
      simp only [PqxdhRecordLiftWorld.initializeServer, eraseCoin, StateT.run, found, map_pure, Prod.map, id_eq]
  · cases effect with
    | inl coin =>
      rw [worldImpl_effects]
      change Prod.map id eraseCoin <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run world =
        (PqxdhRecordLiftWorld.sampled (unifSpec.query coin : ProbComp _)).run (eraseCoin world)
      simpa only [simulateQ_spec_query, RegistrationWorldCoinCompiler.envCoin] using
        (RegistrationWorldCoinCompiler.coins_erase (unifSpec.query coin : ProbComp _) world).trans
          (RegistrationWorldCoinCompiler.sampled_erase (unifSpec.query coin : ProbComp _) world)
    | inr request => exact False.elim allowed
  · exact False.elim allowed

/-- Every startup-only program compares on the exact reached World through the existing coin projection. -/
theorem startup_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (allowed : work.AllQueriesSatisfy StartupQuery)
    (world : PqxdhRecordLiftWorld.State n) :
    Prod.map id eraseCoin <$> (simulateQ (worldImpl setup codec route) work).run world =
      (simulateQ (nativeStartup setup codec route) work).run (eraseCoin world) :=
  map_run_allowed _ _ StartupQuery (fun _ => True) eraseCoin
    (fun _ _ _ _ _ _ => trivial) (fun query state scope _ => startup_query setup codec route query scope state)
    work allowed world trivial

/-- Native analysis of an actual coinLift sampler is precisely the existing native sampled computation. -/
theorem native_startup_coins (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : ProbComp A) (world : PqxdhRecordLiftWorld.State n) :
    (simulateQ (nativeStartup setup codec route) (simulateQ coinLift work)).run world =
      (PqxdhRecordLiftWorld.sampled work).run world := by
  rw [← QueryImpl.simulateQ_compose]
  change (simulateQ nativeCoin work).run world = _
  exact RegistrationWorldCoinCompiler.native_program work world
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.StartupQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.StartupQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.nativeStartup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.nativeStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_startup_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_startup_coins
