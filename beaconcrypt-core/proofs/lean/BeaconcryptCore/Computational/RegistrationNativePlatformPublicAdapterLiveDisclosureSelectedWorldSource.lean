-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource
/-! The entire ongoing selected-material World compiler is related internally to the literal native comparison World. Both actual record roles, stored AD, administrative capabilities, exact attempted-frame publication, persistent state and the public CBOR gate are retained. The fixed-table local comparison exposes only its separately accounted selected-nonce stop; adaptive hybrid distribution and cryptographic bounds remain consuming obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open PqxdhRecordLiftInterface
variable {n : Nat} {P E : Type}
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

noncomputable def Stops (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (query : (WorldSpec n).Domain) (before : State n) (component : SourceState) : Prop :=
  match query with
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr (.inl query)) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource.Stops
      prior parent target nonce next query before component
  | .inr (.inr (.inr (owner, query))) => RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource.Stops
      prior parent target nonce next owner query before component

/-- Every complete World query preserves its actual native result, all World fields, attempted frames and P/cache before the separately charged nonce stop; all correspondence is derived from the actual reached source laws internally. -/
theorem handler_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) (component : SourceState)
    (clear : ¬ Stops prior parent target nonce next query before component) :
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler source reserve
          prior parent target nonce next route read query).run before).run.run previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.handler source reserve
            (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) route read query).run
            (native key before)).run previous)).run component := by
  rcases query with created | (effect | (record | ⟨owner, record⟩))
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource.initialize_source
      source.crypto key (RawCtxUniversalDecoder.decoder read) created before previous component
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldAdministrativeSource.effects_source
      source.crypto key (RawCtxUniversalDecoder.decoder read) effect before previous component
  · cases record with
    | inl input =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource.server_source
        source reserve prior parent key target nonce next route read (.inl input) before previous component clear
    | inr raw =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldServerSource.server_source
        source reserve prior parent key target nonce next route read (.inr raw) before previous component clear
  · cases record with
    | inl plaintext =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource.beacon_source
        source reserve prior parent key target nonce next read owner (.inl plaintext) before previous component clear
    | inr raw =>
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRecordSource.beacon_source
        source reserve prior parent key target nonce next read owner (.inr raw) before previous component clear

noncomputable def GuardedStops (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (query : (WorldSpec n).Domain) (before : State n) (component : SourceState) : Prop :=
  match CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell before) with
  | some _ => False
  | none => Stops prior parent target nonce next query before component

/-- The actual public CBOR/refusal gate preserves the complete same World source execution and never reads a selected key or material slot to choose refusal. -/
theorem guarded_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) (component : SourceState)
    (clear : ¬ GuardedStops prior parent target nonce next query before component) :
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler source reserve
            prior parent target nonce next route read) query).run before).run.run previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.guarded source reserve
            (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) route read query).run
            (native key before)).run previous)).run component := by
  cases refused : CborRecordWorldClient.refusal query
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell before) with
  | none =>
    have available : ¬ Stops prior parent target nonce next query before component := by
      simpa only [GuardedStops, refused] using clear
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.guarded, StateT.run,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell_source, refused] using
        handler_source source reserve prior parent key target nonce next route read query before previous component available
  | some reply =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.guarded, StateT.run,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldGuard.shell_source, refused,
      OptionT.run_pure, pure_apply, simulateQ_pure, map_pure, Option.map_some, Prod.map, id_eq]

/-- The complete production World compiler uses the actual full source response derived internally at the selected address. Its comparison endpoint is the literal existing KnownWorld handler and original public refusal gate. -/
theorem production_source {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain)
    (before : State n) (previous : P) (component : SourceState)
    (clear : let output := PqxdhJointKdf.productionStream setup.source.crypto (RawCtxSelectedParentPrivatePatch.targetAddress target)
      ¬ GuardedStops (PqxdhJointKdf.productionStream setup.source.crypto) none target
        (PqxdhOrderedChainHybrids.material output).2 (PqxdhOrderedChainHybrids.nextChain output) query before component) :
    let prior := PqxdhJointKdf.productionStream setup.source.crypto
    let output := prior (RawCtxSelectedParentPrivatePatch.targetAddress target)
    let key := (PqxdhOrderedChainHybrids.material output).1
    let nonce := (PqxdhOrderedChainHybrids.material output).2
    let next := PqxdhOrderedChainHybrids.nextChain output
    (fun result => (result.1.1.map (Prod.map id (native key)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler setup.source reserve
            prior none target nonce next route codec.frameRead) query).run before).run.run previous)).run component =
      (fun result => (some result.1.1, result.1.2, result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto key)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route query).run
            (native key before)).run previous)).run component := by
  dsimp only
  have actual := guarded_source setup.source reserve (PqxdhJointKdf.productionStream setup.source.crypto) none
    (PqxdhOrderedChainHybrids.material (PqxdhJointKdf.productionStream setup.source.crypto
      (RawCtxSelectedParentPrivatePatch.targetAddress target))).1 target
    (PqxdhOrderedChainHybrids.material (PqxdhJointKdf.productionStream setup.source.crypto
      (RawCtxSelectedParentPrivatePatch.targetAddress target))).2
    (PqxdhOrderedChainHybrids.nextChain (PqxdhJointKdf.productionStream setup.source.crypto
      (RawCtxSelectedParentPrivatePatch.targetAddress target)))
    route codec.frameRead query before previous component clear
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.production_table,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldNativeModel.guarded_production setup codec reserve route] at actual
  exact actual


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.guarded_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.guarded_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.production_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.production_source
