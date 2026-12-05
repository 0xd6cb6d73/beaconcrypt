-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel
/-! Current World initialization and administrative capabilities retain the opaque dictionary's exact source interpretation below the outer stop layer. Actual seed sampling, installation, effects and complete platform/component state are preserved. Administrative operations never add a selected-material stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open AdaptiveCtxDynamicKnownKeys AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open PqxdhRecordLiftInterface
variable {n : Nat} {P : Type}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT S m X) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before
private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) : (StateT.lift work) before = (fun value => (value, before)) <$> work :=
  bind_pure_comp _ _

/-- Actual World initialization retains its full source native view and exact P/component execution, with an ordinary successful outer result. -/
theorem initialize_source (crypto : Pqxdh.Crypto) (key : RootOutput) (decode : RawDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (before : State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((OptionT.lift
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.initializeWorld created).run before)).run.run
            previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true decode crypto key)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld created).run
            (native key before)).run previous)).run component := by
  have actual := congrArg (fun work => (simulateQ (sourceImpl true decode crypto key) work).run component)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.initialize_source key created before previous)
  have mapped := congrArg (fun work => (fun result => (some result.1.1, result.1.2, result.2.cache)) <$> work) actual
  simp only [OptionT.run_lift, bind_pure_comp, StateT.run, map_apply, simulateQ_map, Functor.map_map, Option.map_some] at mapped ⊢
  convert mapped using 1
  congr 1

/-- Every actual administrative capability preserves its whole native World and actual seed/effect computation, with no selected nonce-stop branch. -/
theorem effects_source (crypto : Pqxdh.Crypto) (key : RootOutput) (decode : RawDecoder)
    (query : (EnvEffects n).Domain) (before : State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.privateWork
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.effects query)).run before).run.run previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true decode crypto key)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork
            (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query)).run (native key before)).run previous)).run component := by
  have actual := congrArg (fun work => (simulateQ (sourceImpl true decode crypto key) work).run component)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrative.effects_source key query before)
  have mapped := congrArg (fun work => (fun result => (some result.1, previous, result.2.cache)) <$> work) actual
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.privateWork,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork,
    OptionT.run_lift, bind_pure_comp, StateT.run, lift_apply, map_apply, simulateQ_map, Functor.map_map, Option.map_some] at mapped ⊢
  convert mapped using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource.initialize_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource.initialize_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource.effects_source
