-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformIdentityFinishControllerHashBounds
/-! Literal World-only source compilation preserves the actual native uniform fee. Mandatory response authentication derives its128-byte fee from its two source hash positions, before any selected owner or success condition. -/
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
/-- The World-only source fee counts actual draws and hash/cache seed work; native private KEM work is on its separate source ledger. -/
def PrefixTrustedCost : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain → Nat
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query
  | .inr _ => 0
private theorem world_restrict_bound
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)))
    (cap : Nat) (bounded : Weighted PrefixTrustedCost work cap) :
    Weighted RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict work allowed) cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    rcases query with world | other
    · rw [Weighted, isQueryBound_query_bind_iff] at bounded
      change Weighted _ (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query world) >>= fun reply =>
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (next reply)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)) cap
      rw [Weighted, isQueryBound_query_bind_iff]
      exact ⟨bounded.1, fun reply => ih reply _ _ (bounded.2 reply)⟩
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)
/-- This literal compiler transport consumes an internal source AST fee while preserving every reply and both mutable source state coordinates. -/
theorem prefix_world_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (cap : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (bounded : Weighted PrefixTrustedCost ((work.run owners).run environment) cap) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps qEncap)
      (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment) cap := by
  change Weighted _ (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict ((work.run owners).run environment)
      (quiet owners environment))) cap
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ _ cap
    (world_restrict_bound _ _ cap bounded)
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
    Weighted, isQueryBound_query_iff]
private theorem response_leaf (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Request) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted PrefixTrustedCost
      (((RegistrationNativeBeaconFrontend.authentication (n := n) setup source query).run owners).run environment)
      (if RegistrationResponseHashBounds.IsHash query then 64 else 0) := by
  cases query <;> simp [RegistrationNativeBeaconFrontend.authentication, RegistrationNativeBeaconFrontend.hash,
    RegistrationNativeBeaconFrontend.effect, StateT.run_lift, StateT.run_map,
    PrefixTrustedCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
    RegistrationResponseHashBounds.IsHash, Weighted, isQueryBound_query_iff]
/-- The complete mandatory actual response controller has two hash positions and no other uniform source work, on every authentication reply. -/
theorem prefix_response_source_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted PrefixTrustedCost
      (((simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) setup source)
        (RegistrationResponseExecutor.begin pending packet)).run owners).run environment) 128 := by
  exact RegistrationNativeWeightedContext.run_bound
    (fun query => if RegistrationResponseHashBounds.IsHash query then 64 else 0) PrefixTrustedCost
    (RegistrationNativeBeaconFrontend.authentication setup source) _ 128 owners environment
    (PqxdhRecordLiftCtxProgramBounds.weighted_indicator RegistrationResponseHashBounds.IsHash 64 _ 2
      (RegistrationResponseHashBounds.begin_hash_bound pending packet))
    (response_leaf setup)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixTrustedCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixTrustedCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_world_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_world_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_response_source_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_response_source_fee
