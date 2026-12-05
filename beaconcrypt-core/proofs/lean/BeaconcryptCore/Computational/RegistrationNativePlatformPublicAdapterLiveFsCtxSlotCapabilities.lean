-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotLegacyInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotNativeHash

/-! The actual raw World capabilities retain original presence, owner lifecycle, guarded reference installation and shared hashing. Raw installation is uncharged; the original effects wrapper supplies its separate class charge. Source interpretation retains the complete Record and CTX state at every branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem capability_state_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Literal raw capabilities preserve every original guard and use only the typed actual leaf callbacks. -/
noncomputable def capability {n : Nat} : QueryImpl (CapabilitySpec n)
    (StateT (RecordState n) (OracleComp ServiceSpec))
  | .peerPresent keyId => fun before => pure
      ((before.server.bind fun server => server.records.server.peers keyId).isSome, before)
  | .ownerPresent owner => fun before => pure ((before.owners[owner]?).isSome, before)
  | .appendOwner _ _ phase => fun before => pure
      (before.owners.length, { before with owners := before.owners ++ [.inactive phase] })
  | .advanceOwner owner phase => fun before =>
      match before.owners[owner]? with
      | some (.inactive previous) =>
          if PqxdhRecordLiftWorld.LegalAdvance previous phase then
            pure (true, { before with owners := before.owners.set owner (.inactive phase) })
          else pure (false, before)
      | _ => pure (false, before)
  | .installServer keyId binding ref => installServerRef keyId binding ref
  | .installBeacon owner shell ref => installBeaconRef owner shell ref
  | .hash bytes => publicHash bytes

/-- Source-only bookkeeping retains unchanged CTX state except the actual public-hash history/cache update. -/
def afterCapability {n : Nat} (query : (CapabilitySpec n).Domain)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (record : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    Nat × AdaptiveCtxDynamicKnownKeys.SourceState :=
  match query with
  | .hash bytes => (ctx.1, Known.afterHash bytes ctx.2 record.primitive.2)
  | _ => ctx

/-- Every raw capability preserves its exact original reply/full World plus all CTX histories and actual shared cache. -/
theorem capability_source {n : Nat}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (CapabilitySpec n).Domain) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((capability query).run before))).run ctx =
    (fun result => (result, afterCapability query ctx result.2)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH query).run
          (projectRecord key ctx.2.cache before)) := by
  cases query with
  | peerPresent keyId =>
      simp [capability, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH, StateT.run,
        projectRecord, RawCtxGenericRoleStorage.mapServer, afterCapability, capability_state_pure_apply]
      cases before.server <;> simp
  | ownerPresent owner =>
      simp [capability, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH, StateT.run,
        projectRecord, afterCapability, capability_state_pure_apply]
  | appendOwner identifier binding phase =>
      simp [capability, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH, StateT.run,
        projectRecord, projectPhase, afterCapability, capability_state_pure_apply]
  | advanceOwner owner phase =>
      simp only [capability, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
        StateT.run, projectRecord, List.getElem?_map, afterCapability]
      cases found : before.owners[owner]? with
      | none => simp [capability_state_pure_apply]
      | some previous => cases previous with
        | inactive previous =>
            by_cases allowed : PqxdhRecordLiftWorld.LegalAdvance previous phase
            · simp [projectPhase, allowed, capability_state_pure_apply, List.map_set]
            · simp [projectPhase, allowed, capability_state_pure_apply]
        | established shell kernel => simp [projectPhase, capability_state_pure_apply]
  | installServer keyId binding ref =>
      exact install_server_ref_source real decode ctxCrypto key crypto world stop direction ordinal keyId binding ref before ctx
  | installBeacon owner shell ref =>
      exact install_beacon_ref_source real decode ctxCrypto key crypto world stop direction ordinal owner shell ref before ctx
  | hash bytes =>
      exact public_hash_source real decode ctxCrypto key crypto world stop direction ordinal bytes before ctx domain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterCapability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterCapability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerRef,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconRef,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel]
