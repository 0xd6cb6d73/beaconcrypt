-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixBundleSource
/-! Every actual native Word typed callback derives a finite native fee from its source body. The conservative common callback allowance retains genuine private key births and exposed getter discard costs; source callback counts are discharged separately at the actual prefix program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- A common native source envelope adds the individually derived constructor, Init, Accept, Build, Finish, record and direct-query fees. -/
def PrefixCallbackBase (qSign : Nat) (caps : Caps) (qEncap : Nat) : Nat :=
  160 + (96 + 2 * caps.packet) + (64 + (caps.registration + (32 + (32 + qEncap)))) +
    (64 + (caps.peer + (3 * qSign + 320 + (4 * caps.bytes + 3 * caps.packet)))) +
    192 + (64 + caps.bytes) + 64 + 1
/-- The callback envelope additionally retains one genuine private key-generation fallback per source-counted constructor. -/
def PrefixCallbackFee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat) : Nat :=
  PrefixCallbackBase qSign caps qEncap + qKeygen
private theorem typed_native_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps (32 + qEncap))
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
        setup checks wire query) (PrefixCallbackBase qSign caps qEncap) := by
  cases query with
  | inl coin =>
    apply RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee qSign caps (32 + qEncap)
    simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
      PrefixCallbackBase, Weighted, isQueryBound_query_iff]
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ _ _
        (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.typed_fee qSign caps (32 + qEncap)
          setup checks wire edPin mlPin keyId) (by unfold PrefixCallbackBase; omega)
    | bundle index =>
      exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ _ _
        (prefix_bundle_typed_fee qSign caps (32 + qEncap) setup checks wire index) (by unfold PrefixCallbackBase; omega)
    | accept packet =>
      exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ _ _
        (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.typedAccept_fee qSign caps (32 + qEncap) checks packet)
        (by unfold PrefixCallbackBase; omega)
    | finish index packet =>
      exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ _ _
        (prefix_finish_fee qSign caps (32 + qEncap) setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet)
        (by unfold PrefixCallbackBase; omega)
    | _ =>
      apply RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee qSign caps (32 + qEncap)
      all_goals simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.currentCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.cost,
        RegistrationNativePlatformPublicExternalRecords.IsSend,
        PrefixCallbackBase, Weighted, isQueryBound_query_iff, isQueryBound_map_iff]
      all_goals omega
/-- Every actual typed native Word callback has its complete conservative source fee, including actual private births and either getter exposure mode. -/
theorem prefix_typed_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    Weighted (PrefixWordCost qSign caps qKeygen qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
        setup checks wire query) (PrefixCallbackFee qSign caps qKeygen qEncap) := by
  unfold PrefixWordCost PrefixCallbackFee
  have births : (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      setup checks wire query).IsQueryBoundP
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates 1 :=
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.typed_bound setup checks wire query).mono
      (by split_ifs <;> omega)
  have marked := PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates qKeygen _ 1 births
  simpa only [Nat.mul_one] using
    PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ _ _ _
      (typed_native_fee qSign caps qEncap setup checks wire query) marked
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixCallbackBase' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixCallbackBase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixCallbackFee' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixCallbackFee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_typed_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_typed_fee
