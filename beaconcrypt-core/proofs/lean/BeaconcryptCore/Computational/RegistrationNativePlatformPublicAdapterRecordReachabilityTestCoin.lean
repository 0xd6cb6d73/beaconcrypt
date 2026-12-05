-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original Test bit changes actual primitive accounting while preserving every sender kernel, owner, peer, KEM pool and cache. The source support retains its actual sampled poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

/-- An actual typed primitive coin changes only native World primitive counters, retaining its exact reached source poststate. -/
theorem coin_frame (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (size : Nat) (reply : Fin (size + 1))
    (before after : Native n) (previous next : Unit)
    (supported : ((reply, after), next) ∈ support
      (((implementation sharedTag hmac created owned (.inl size)).run before).run previous)) :
    ∃ counts, after = RegistrationNativePlatformOrdinaryExperiment.replaceWorld before
      {before.server.world.world.1 with primitive := (counts, before.server.world.world.1.primitive.2)} := by
  change ((reply, after), next) ∈ support
    ((simulateQ RegistrationNativePlatformMldsaProgram.coins
      ((RegistrationNativeExperiment.handler (taggedSetup sharedTag hmac) checks wire
        RegistrationNativePlatformPublicAdapterRouting.route
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac)
        created control owned (.inl size)).run before)).run previous) at supported
  have native := RegistrationNativePlatformHashReceipt.native_support
    RegistrationNativePlatformMldsaProgram.coins _ (reply, after) previous next supported
  simp only [RegistrationNativeExperiment.handler, RegistrationNativeExperiment.world,
    RegistrationNativeExperiment.server, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.sampled,
    StateT.run, bind_pure_comp, Functor.map_map] at native
  rw [support_map] at native
  obtain ⟨packet, _drawn, same⟩ := native
  cases same
  exact ⟨_, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame
