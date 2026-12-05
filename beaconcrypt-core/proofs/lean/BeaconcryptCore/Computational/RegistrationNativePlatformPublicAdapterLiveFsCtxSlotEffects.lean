-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotCapabilities

/-! Every actual World effect retains its original class charge before the raw capability or counted coin callback, including denial. Typed installation remains a separate internally charged interface. Full source equations keep the complete reached Record and CTX state with no additional sampler or body certificate. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The actual effect class is charged before its original raw capability or counted uniform callback. -/
noncomputable def effects {n : Nat} : QueryImpl (EnvEffects n)
    (StateT (RecordState n) (OracleComp ServiceSpec)) := fun query before =>
  match query with
  | .inl coin => (sampled (unifSpec.query coin : ProbComp _)).run (chargeKind (effectKind query) before)
  | .inr request => (capability request).run (chargeKind (effectKind query) before)

/-- Source-only CTX bookkeeping comes only from the actual raw capability branch. -/
def afterEffect {n : Nat} (query : (EnvEffects n).Domain)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (record : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    Nat × AdaptiveCtxDynamicKnownKeys.SourceState :=
  match query with
  | .inl _ => ctx
  | .inr request => afterCapability request ctx record

/-- Every real effect keeps the exact original charged reply/full World and complete CTX state. -/
theorem effects_source {n : Nat}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((effects query).run before))).run ctx =
    (fun result => (result, afterEffect query ctx result.2)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH query).run
          (projectRecord key ctx.2.cache before)) := by
  cases query with
  | inl coin =>
      simpa only [effects, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
        StateT.run, charge_kind_source, afterEffect, EnvEffects, OracleSpec.Range, OracleSpec.add_apply_inl] using
        sampled_source real decode ctxCrypto key crypto world stop direction ordinal
          (unifSpec.query coin : ProbComp _) (chargeKind (effectKind (n := n) (.inl coin)) before) ctx
  | inr request =>
      simpa only [effects, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
        StateT.run, charge_kind_source, afterEffect, EnvEffects, OracleSpec.Range, OracleSpec.add_apply_inr] using
        capability_source real decode ctxCrypto key crypto world stop direction ordinal request
          (chargeKind (effectKind (n := n) (.inr request)) before) ctx domain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterEffect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterEffect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_source]
