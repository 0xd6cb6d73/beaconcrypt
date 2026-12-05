-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting
/-! The actual Beacon record phase/controller is compiled through the complete selected owner with its literal frame journal, original stored shell and all raw attempts. Native inactive rejection and every optional opening or writer refusal remain distinct from the explicit selected nonce stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
variable {P E : Type}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT S m X) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

noncomputable def Stops (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : Phase × Nat) (component : SourceState) : Prop :=
  match before.1 with
  | .inactive _ => False
  | .established shell kernel => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops
      prior parent target nonce next shell.identityKeyId query
      ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩ component

/-- The complete source Beacon record phase has the same optional reply, whole native phase/kernel/raw state, all attempted frames and dynamic P/cache before the separately charged nonce stop. -/
theorem handler_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : Phase × Nat) (previous : P) (component : SourceState)
    (clear : ¬ Stops prior parent target nonce next query before component) :
    (fun result => ((result.1.1.1.map (Prod.map id
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.native key)), result.1.1.2),
      result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.handler
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve
            prior parent target nonce next) read query).run before).run).run []).run previous)).run component =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.native key before)))).run
              (previous, component.cache) := by
  cases phase : before.1 with
  | inactive phase =>
    cases query <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.native,
        PqxdhRecordLiftBeacon.handler, PqxdhRecordLiftBeacon.rejected, nativePhase,
        StateT.run, pure_apply, phase, OptionT.run_pure, simulateQ_pure, PqxdhDeploymentNative.logged_pure, map_pure]
    all_goals simp only [Option.map_some, Prod.map,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.native, phase, nativePhase, id_eq]
  | established shell kernel =>
    have available : ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops
        prior parent target nonce next shell.identityKeyId query
        (⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩ :
          RawCtxChainOwner.State Kernel Unit) component := by simpa only [Stops, phase] using clear
    let update := fun result : Option (RawCtxMixedOwner.SourceSpec.Range query × RawCtxWholeOwner.OwnerState Unit) × Frames =>
      (result.1.map (fun actual => (actual.1,
        (⟨.established shell actual.2.owner.kernel, actual.2.rawAttempts⟩ : PqxdhRecordLiftBeacon.State))), result.2)
    have compiled := congrArg (fun work => (fun result => (update result.1, result.2)) <$> work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.owner_source source reserve
        prior parent key target nonce next shell.identityKeyId read query
        (⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩ :
          RawCtxChainOwner.State Kernel Unit) previous component available)
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.native,
      PqxdhRecordLiftBeacon.handler, nativePhase, phase, bind_pure_comp,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation,
      OptionT.run_map, OptionT.run_mk, StateT.run, map_apply, simulateQ_map,
      PqxdhDeploymentNative.logged_map, Functor.map_map] at compiled ⊢
    convert compiled using 1
    all_goals congr 1
    all_goals funext result
    all_goals cases result.1.1.1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource.handler_source
