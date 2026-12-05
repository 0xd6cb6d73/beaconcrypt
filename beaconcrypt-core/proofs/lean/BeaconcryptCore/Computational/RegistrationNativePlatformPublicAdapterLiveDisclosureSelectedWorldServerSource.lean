-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication
/-! The actual Server World step retains the entire opaque World, stored-AD peer map, attempted-frame publication and dynamic platform state under the same source comparison lookup. Complete source state/cache transport is derived from reached owner/routing laws; no whole-method or run equation is a premise. The selected nonce stop is separately accounted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource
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
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n) (component : SourceState) : Prop :=
  match before.server with
  | none => False
  | some server => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource.Stops
      prior parent target nonce next PqxdhRefinement.absBytes (fun _ => server.sender) query server.records component

/-- One entire current Server World record step preserves every native World field and actual P/cache, including failed-writer frames, before its explicit selected nonce stop. -/
theorem server_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n) (previous : P) (component : SourceState)
    (clear : ¬ Stops prior parent target nonce next query before component) :
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep source reserve
          prior parent target nonce next route read query).run before).run.run previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.serverStep source reserve
            (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) route read query).run
            (native key before)).run previous)).run component := by
  cases found : before.server with
  | none =>
    have missing : (native key before).server = none := by simp only [native, found, Option.map_none]
    cases query <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.serverStep,
        found, missing, StateT.run, OptionT.run_pure, pure_apply, simulateQ_pure, map_pure, Option.map_some, Prod.map, id_eq]
  | some server =>
    have present : (native key before).server = some (nativeServer key server) := by
      simp only [native, found, Option.map_some]
    have available : ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource.Stops
        prior parent target nonce next PqxdhRefinement.absBytes (fun _ => server.sender) query server.records component := by
      simpa only [Stops, found] using clear
    let update := fun result : (Option (RawCtxServerMixed.SourceSpec.Range query ×
        RawCtxServerRouting.State Unit (Array U8 151#usize)) × Frames) × (P × CtxRomAuth.CtxRO.QueryCache) =>
      (result.1.1.map (fun actual => (actual.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.produce (PqxdhDeploymentNative.serverTag query) result.1.2
          { native key before with server := some { nativeServer key server with records := actual.2 } })), result.2)
    have compiled := congrArg (fun work => update <$> work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredSource.handler_source source reserve
        prior parent key target nonce next PqxdhRefinement.absBytes (fun _ => server.sender) route read query
        server.records previous component available)
    let work := PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
      (fun _ => server.sender) route read query).run (nativeServer key server).records)
    have original := congrArg (fun computation => (fun result =>
      (some (result.1.1.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.produce (PqxdhDeploymentNative.serverTag query) result.1.2
          { native key before with server := some { nativeServer key server with records := result.1.1.2 } }), result.2)) <$> computation)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compiled_source source reserve
        (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) key
        (RawCtxUniversalDecoder.decoder read) work previous component)
    simp only [Functor.map_map, update, Option.map_some] at compiled original
    have joint := compiled.trans original.symm
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.serverStep,
      found, present, OptionT.run_mk, StateT.run, map_apply, simulateQ_map, bind_pure_comp, Functor.map_map, work] at joint ⊢
    convert joint using 1
    all_goals congr 1
    all_goals funext result
    all_goals cases result.1.1.1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource.server_source
