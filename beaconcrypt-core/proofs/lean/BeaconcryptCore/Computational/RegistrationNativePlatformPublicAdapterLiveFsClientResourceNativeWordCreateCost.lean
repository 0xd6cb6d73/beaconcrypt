-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate
/-! The actual Word constructor derives its native fee from its three source effect ledgers, with reserved KEM generation kept in the separate preparation bill. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Trusted" => RegistrationNativeBeaconFrontend.Trusted n KemSK
local notation "Actual" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)
private def trustedCost (query : (Trusted).Domain) : Nat :=
  RegistrationNativeTrustedCosts.bill 32 .coin query +
    (64 * RegistrationNativeTrustedCosts.bill 32 .hash query +
      64 * RegistrationNativeTrustedCosts.bill 32 .administrative query)
private theorem trusted_fee (qSign : Nat) (caps : Caps) (query : (Trusted).Domain) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost qSign caps)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E) query)
      (trustedCost query) := by
  rcases query with world | (other | (pool | key))
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
    QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    Weighted, isQueryBound_query_iff,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost]
  · cases world with
    | inl coin => simp [trustedCost, RegistrationNativeTrustedCosts.bill, PqxdhRecordLiftInterface.effectKind,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost]
    | inr capability =>
      cases capability <;> simp [trustedCost, RegistrationNativeTrustedCosts.bill, PqxdhRecordLiftInterface.effectKind,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost]
      all_goals rename_i _ _ reference
      all_goals cases reference <;> simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost]
  · cases other <;> simp [trustedCost, RegistrationNativeTrustedCosts.bill,
      RegistrationNativePrimitiveCosts.coinCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost]
private theorem create_trusted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (trustedCost (n := n) (KemSK := KemSK))
      (((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run owners).run environment) 160 := by
  have coins := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound (n := n) setup source 32 edPin mlPin keyId owners environment .coin
  have hashes := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound (n := n) setup source 32 edPin mlPin keyId owners environment .hash
  have installs := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound (n := n) setup source 32 edPin mlPin keyId owners environment .administrative
  have tail := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ _ _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ _ _ hashes)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ _ _ installs)
  change Weighted (fun query => RegistrationNativeTrustedCosts.bill 32 .coin query +
    (64 * RegistrationNativeTrustedCosts.bill 32 .hash query + 64 * RegistrationNativeTrustedCosts.bill 32 .administrative query)) _ _
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill,
    RegistrationNativeCreateCosts.preparedBill, RegistrationNativeCreateCosts.administrativeCost,
    RegistrationNativePrimitiveCosts.coinCost] using
      PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ _ _ _ coins tail

private theorem create_old (qSign : Nat) (caps : Caps) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (n := n) (source := source) (E := E) (KemSK := KemSK))
        (((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run owners).run environment)) 160 :=
  PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ _ 160
    (create_trusted setup edPin mlPin keyId owners environment) (trusted_fee qSign caps)
/-- The actual complete source constructor body has an internally derived conservative native fee. -/
theorem source_fee (qSign : Nat) (caps : Caps) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost qSign caps)
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire
        (.inr (.create edPin mlPin keyId))) 160 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
    RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.beacon,
    simulateQ_bind]
  simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    Weighted, isQueryBound_query_bind_iff,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost]
  intro before
  change Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost qSign caps) _ 160
  rw [← Nat.add_zero 160]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 160 0
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
      QueryImpl.simulateQ_compose] using create_old qSign caps setup edPin mlPin keyId before.beacons
        (RegistrationWorldAgreementCompiler.erase before.server.world)
  · intro result
    simp [Weighted, isQueryBound_query_bind_iff, isQueryBound_map_iff, isQueryBound_query_iff,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost]

/-- The literal actual Word constructor derives its fee without a caller source, callback or query-count certificate. -/
theorem typed_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire
        (.inr (.create edPin mlPin keyId))) 160 :=
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee qSign caps qEncap _ _ 160
    (source_fee qSign caps setup checks wire edPin mlPin keyId)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.source_fee

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.typed_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.typed_fee

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.source_fee includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.actualCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.typed_fee includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost.source_fee,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordLiteralCost.compile_fee]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.create includes [
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.prepare,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.appendBorn]
