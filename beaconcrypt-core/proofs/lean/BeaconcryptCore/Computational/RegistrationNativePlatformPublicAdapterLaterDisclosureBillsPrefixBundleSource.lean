-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixBundle
/-! The complete actual Init source wrapper transports its derived publication fee into the literal native Word syntax, retaining every native get/commit and writer outcome. -/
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
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem bundle_handler_fee (qSign : Nat) (caps : Caps)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (n := n) (source := source) query))
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost caps.packet query) := by
  rcases query with (world | kernel) | writer
  · cases world with
    | inl coin => simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, Weighted, isQueryBound_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost]
    | inr capability =>
      cases capability <;> simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, Weighted, isQueryBound_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost]
  · rcases kernel with other | (pool | key)
    · cases other <;> simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativeKemServerInterface.lift, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, Weighted, isQueryBound_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost]
    · cases pool <;> simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativeKemServerInterface.lift, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, Weighted, isQueryBound_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost]
    · simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativeKemServerInterface.lift, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, Weighted, isQueryBound_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost]
  · simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, Weighted, isQueryBound_query_iff,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.currentCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost]
private theorem bundle_inner_fee (qSign : Nat) (caps : Caps) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (n := n) (source := source))
          (((RegistrationNativePlatformGenericBundle.program E setup source index).run owners).run environment)))
      (96 + 2 * caps.packet) := by
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ _ _
    (prefix_bundle_program_fee (n := n) (E := E) caps.packet setup index owners environment) (bundle_handler_fee (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps)
/-- The actual complete typed Init source wrapper pays only its derived fresh scalar, shared hash and two writer allowances. -/
theorem prefix_bundle_source_fee (qSign : Nat) (caps : Caps) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire) (index : Nat) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps)
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire
        (.inr (.bundle index))) (96 + 2 * caps.packet) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
    RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler,
    RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind]
  simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    Weighted, isQueryBound_query_bind_iff,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost]
  intro before
  change Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps) _ _
  rw [← Nat.add_zero (96 + 2 * caps.packet)]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ (96 + 2 * caps.packet) 0
  · exact bundle_inner_fee (n := n) (E := E) qSign caps setup index before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world)
  · intro result
    simp [Weighted, isQueryBound_query_bind_iff, isQueryBound_map_iff,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost]
/-- The actual native Word Init callback inherits the complete source fee through its literal compiler. -/
theorem prefix_bundle_typed_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (index : Nat) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire
        (.inr (.bundle index))) (96 + 2 * caps.packet) :=
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee qSign caps qEncap _ _ _
    (prefix_bundle_source_fee qSign caps setup checks wire index)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_bundle_source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_bundle_source_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_bundle_typed_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_bundle_typed_fee
