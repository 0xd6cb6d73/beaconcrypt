-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication
/-! One complete Beacon World record step retains every actual owner, native phase/kernel, attempted raw count and writer frame under opaque interpretation. The source comparison lookup and full dynamic platform/shared cache are the same; only the explicit selected nonce stop is separately accounted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
variable {n : Nat} {P E : Type}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT S m X) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

noncomputable def Stops (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n) (component : SourceState) : Prop :=
  match before.owners[owner]? with
  | none => False
  | some phase => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource.Stops
      prior parent target nonce next query (phase, before.ownerRaw owner) component

/-- The complete current Beacon World record step preserves the exact native owner list, source refusal, raw counters, failed-writer frames and dynamic P/cache before its explicit selected nonce stop. -/
theorem beacon_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n) (previous : P) (component : SourceState)
    (clear : ¬ Stops prior parent target nonce next owner query before component) :
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep source reserve
          prior parent target nonce next read owner query).run before).run.run previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.beaconStep source reserve
            (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) read owner query).run
            (native key before)).run previous)).run component := by
  cases found : before.owners[owner]? with
  | none =>
    have missing : (native key before).owners[owner]? = none := by
      simp only [native, List.getElem?_map, found, Option.map_none]
    cases query <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.beaconStep,
        found, missing, StateT.run, OptionT.run_pure, pure_apply, simulateQ_pure, map_pure,
        PqxdhDeploymentNative.absent, Option.map_some, Prod.map, id_eq]
  | some phase =>
    have present : (native key before).owners[owner]? = some (nativePhase key phase) := by
      simp only [native, List.getElem?_map, found, Option.map_some]
    have available : ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource.Stops
        prior parent target nonce next query (phase, before.ownerRaw owner) component := by
      simpa only [Stops, found] using clear
    let update := fun result : (Option (RawCtxMixedOwner.SourceSpec.Range query × PqxdhRecordLiftBeacon.State) × Frames) ×
        (P × CtxRomAuth.CtxRO.QueryCache) =>
      (result.1.1.map (fun actual => (actual.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.1.2
          { native key before with owners := (native key before).owners.set owner actual.2.phase, ownerRaw := Function.update (native key before).ownerRaw owner actual.2.rawAttempts })), result.2)
    have compiled := congrArg (fun work => update <$> work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconSource.handler_source source reserve
        prior parent key target nonce next read query (phase, before.ownerRaw owner) previous component available)
    let work := PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run
      ⟨nativePhase key phase, before.ownerRaw owner⟩)
    have original := congrArg (fun computation => (fun result =>
      (some (result.1.1.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.1.2
          { native key before with owners := (native key before).owners.set owner result.1.1.2.phase, ownerRaw := Function.update (native key before).ownerRaw owner result.1.1.2.rawAttempts }), result.2)) <$> computation)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compiled_source source reserve
        (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) key
        (RawCtxUniversalDecoder.decoder read) work previous component)
    simp only [Functor.map_map, update, Option.map_some] at compiled original
    have joint := compiled.trans original.symm
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.beaconStep,
      found, present, OptionT.run_mk, StateT.run, map_apply, simulateQ_map,
      bind_pure_comp, Functor.map_map, work,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.phase] at joint ⊢
    convert joint using 1
    all_goals congr 1
    all_goals funext result
    all_goals cases selected : result.1.1.1 with
    | none => rfl
    | some actual =>
      simp only [Option.map_some, Prod.map,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.produce,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.beacon,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.native, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource.beacon_source
