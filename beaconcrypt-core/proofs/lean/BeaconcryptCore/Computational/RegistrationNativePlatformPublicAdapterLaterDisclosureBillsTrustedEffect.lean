-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsTrusted
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsEffectTransport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar
/-! Operational and administrative costs of the actual archival quiet trusted interpreter. Native role sampling is derived from its concrete scalar source, KEM birth from the original key-generation sampler, and every World capability retains its exact category. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EffectKind effectKind)
variable {n : Nat} {I KemSK P X : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Actual early-provider KEM birth uses the original key-generation draw cap only when its pre-generated roster has no next pair; all phases retain the same complete provider state. -/
theorem early_create_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK) :
    ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl .create))).run before).IsTotalQueryBound qKeygen := by
  simp only [RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.ordinary,
    RegistrationNativeSecretWordKemProvider.pool, StateT.run, IsTotalQueryBound, isQueryBound_map_iff]
  split
  · trivial
  · simpa only [IsTotalQueryBound, isQueryBound_map_iff] using keygenBound

/-- Actual early-provider key revelation is a pure lookup and journal update, including every missing-handle and getter phase. -/
theorem early_reveal_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (handle : Nat) (before : RegistrationNativeSecretWordKemProvider.State KemSK) :
    ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl (.reveal handle)))).run before).IsTotalQueryBound 0 := by
  simp only [RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.ordinary,
    RegistrationNativeSecretWordKemProvider.pool, StateT.run, map_pure]
  trivial

private theorem world_core_effect (kind : EffectKind) (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore
      (n := n) (mlSource := source) (KemSK := KemSK) (P := P) query).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (if effectKind query = kind then 1 else 0) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore_run]
  simp only [bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
  split_ifs with hit <;> simp_all

private theorem primitive_core_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (qKeygen : Nat) (kind : EffectKind)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore setup checks representation created query).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (RegistrationNativePrimitiveCosts.coinCost (32 + qKeygen) kind) := by
  have bounded : ((RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run before.world.auxiliary).IsTotalQueryBound
      (32 + qKeygen) := by
    apply (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws setup checks representation
      created.seed query before.world.auxiliary).mono
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost] <;> omega
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, StateT.run, isQueryBoundP_map_iff]
  have actual := RegistrationWorldCoinCompiler.env_bound (n := n) _ (32 + qKeygen) bounded kind
  cases kind <;> simpa [RegistrationNativePrimitiveCosts.coinCost, StateT.run] using actual

private theorem local_effect {S V : Type} (work : StateT S ProbComp V) (cap : Nat)
    (before : S) (bounded : (work.run before).IsTotalQueryBound cap) (kind : EffectKind) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal (n := n) work).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (RegistrationNativePrimitiveCosts.coinCost cap kind) := by
  have actual := RegistrationWorldCoinCompiler.env_bound (n := n) _ cap bounded kind
  cases kind <;> simpa [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
    RegistrationNativePrimitiveCosts.coinCost, StateT.run] using actual

/-- Every actual quiet trusted request has its source-derived effect fee, using only the original key-generation sampler cap for KEM birth. -/
theorem trusted_core_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (kind : EffectKind) (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      (mlSource := source) (P := P) setup checks representation created selected pairs publicKey challenge query).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) (RegistrationNativeTrustedCosts.bill (32 + qKeygen) kind query) := by
  rcases query with query | (other | (birth | key))
  · exact world_core_effect kind query before
  · exact primitive_core_effect setup checks representation created other qKeygen kind before
  · cases birth with
    | create =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, RegistrationNativeTrustedCosts.bill]
      refine local_effect _ (32 + qKeygen) before ?_ kind
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore,
        StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
        (early_create_draws setup selected pairs publicKey challenge qKeygen keygenBound before.provider).mono (by omega)
    | reveal handle =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, RegistrationNativeTrustedCosts.bill]
      refine local_effect _ (32 + qKeygen) before ?_ kind
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore,
        StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
        (early_reveal_draws setup selected pairs publicKey challenge handle before.provider).mono (Nat.zero_le (32 + qKeygen))
    | decapsulate handle ciphertext => trivial
  · trivial

private theorem weighted_effect_iff {K X : Type} {spec : OracleSpec K}
    (work : OracleComp spec X) (predicate : K → Prop) [DecidablePred predicate] (budget : Nat) :
    PqxdhRecordLiftCtxProgramBounds.Weighted (fun query => if predicate query then 1 else 0) work budget ↔ work.IsQueryBoundP predicate budget := by
  unfold PqxdhRecordLiftCtxProgramBounds.Weighted IsQueryBoundP
  apply isQueryBound_congr
  · intro query available
    by_cases hit : predicate query
    · simp only [hit, ite_true, not_true_eq_false, false_or]
      omega
    · simp [hit]
  · intro query available
    by_cases hit : predicate query <;> simp only [hit, ite_true, ite_false, Nat.sub_zero]

private theorem trusted_program_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (kind : EffectKind) (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) X) (cap : Nat)
    (bounded : PqxdhRecordLiftCtxProgramBounds.Weighted (RegistrationNativeTrustedCosts.bill (32 + qKeygen) kind) work cap)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      setup checks representation created selected pairs publicKey challenge) work).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind) cap := by
  apply (weighted_effect_iff _ (fun effect : (PqxdhRecordLiftInterface.EnvEffects n).Domain => effectKind effect = kind) cap).mp
  apply PqxdhRecordLiftCtxProgramBounds.weighted_run (RegistrationNativeTrustedCosts.bill (32 + qKeygen) kind)
    (fun effect => if effectKind effect = kind then 1 else 0) _ work cap before bounded
  intro query current
  apply (weighted_effect_iff _ (fun effect : (PqxdhRecordLiftInterface.EnvEffects n).Domain => effectKind effect = kind)
    (RegistrationNativeTrustedCosts.bill (32 + qKeygen) kind query)).mpr
  exact trusted_core_effect setup checks representation created selected pairs publicKey challenge qKeygen keygenBound kind query current

/-- The actual quiet constructor core derives all effect fees from its literal native constructor and original key-generation sampler, retaining owner and environment reconstruction. -/
theorem create_core_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (kind : EffectKind) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId) id).run before).IsQueryBoundP
      (fun effect => effectKind effect = kind)
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill (32 + qKeygen) kind) := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock,
    StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  exact trusted_program_effect setup checks representation created selected pairs publicKey challenge qKeygen keygenBound kind _ _
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound (n := n) setup source (32 + qKeygen)
      edPin mlPin keyId _ _ kind) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.early_create_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.early_create_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.early_reveal_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.early_reveal_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trusted_core_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trusted_core_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.create_core_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.create_core_effect
