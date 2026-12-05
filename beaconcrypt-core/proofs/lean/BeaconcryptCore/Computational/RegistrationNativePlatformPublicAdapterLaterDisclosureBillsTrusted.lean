-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate
/-! Source constructor and trusted-frontend hash counts for the actual archival World quiet callbacks. The current constructor has no Beacon credential generation or pin fingerprint hash, and every actual KEM or platform sampler remains a coin operation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem weighted_iff {K X : Type} {spec : OracleSpec K}
    (work : OracleComp spec X) (predicate : K → Prop) [DecidablePred predicate] (budget : Nat) :
    Weighted (fun query => if predicate query then 1 else 0) work budget ↔ work.IsQueryBoundP predicate budget := by
  unfold Weighted IsQueryBoundP
  apply isQueryBound_congr
  · intro query available
    by_cases hit : predicate query
    · simp only [hit, ite_true, not_true_eq_false, false_or]
      omega
    · simp [hit]
  · intro query available
    by_cases hit : predicate query <;> simp only [hit, ite_true, ite_false, Nat.sub_zero]

private theorem trusted_bill_hash : RegistrationNativeTrustedCosts.bill (n := n) (KemSK := KemSK) 0 .hash =
    (fun query => if TrustedHash query then 1 else 0) := by
  funext query
  cases query with
  | inl effect => cases effect with
    | inl coin => simp [RegistrationNativeTrustedCosts.bill,
        PqxdhRecordLiftInterface.effectKind, TrustedHash, Hash]
    | inr request => cases request <;>
        simp [RegistrationNativeTrustedCosts.bill, PqxdhRecordLiftInterface.effectKind, TrustedHash, Hash]
  | inr primitive => simp [RegistrationNativeTrustedCosts.bill, RegistrationNativePrimitiveCosts.coinCost, TrustedHash]

/-- The actual current source Beacon constructor has zero shared hashes from every owner and native environment state. -/
theorem create_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run owners).run environment).IsQueryBoundP
      (TrustedHash (KemSK := KemSK)) 0 := by
  have bounded := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound
    (n := n) setup source 0 edPin mlPin keyId owners environment .hash
  rw [trusted_bill_hash] at bounded
  apply (weighted_iff _ (TrustedHash (KemSK := KemSK)) 0).mp
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill,
    RegistrationNativeCreateCosts.preparedBill, RegistrationNativePrimitiveCosts.coinCost,
    RegistrationNativeCreateCosts.administrativeCost, Nat.zero_add] using bounded

private theorem world_core_hash (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore
      (n := n) (mlSource := source) (KemSK := KemSK) (P := P) query) (if Hash query then 1 else 0) := by
  intro before
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore_run]
  simp only [bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
  split_ifs with hit <;> simp_all

/-- The actual trusted quiet interpreter counts exactly its World hash tag; KEM routing and source probability samplers add no hash. -/
theorem trusted_core_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      (mlSource := source) (P := P) setup checks representation created selected pairs publicKey challenge query)
      (if TrustedHash query then 1 else 0) := by
  rcases query with query | (other | (birth | key))
  · exact world_core_hash query
  · intro before
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore, StateT.run,
      isQueryBoundP_map_iff]
    exact coins_hash _
  · cases birth with
    | create | reveal handle => intro before; exact coins_hash _
    | decapsulate handle ciphertext => intro before; trivial
  · intro before; trivial

/-- Every source-derived trusted frontend hash allowance survives the actual quiet compiler with all reply continuations. -/
theorem trusted_program_hash {X : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) X) (cap : Nat)
    (bounded : work.IsQueryBoundP (TrustedHash (KemSK := KemSK)) cap) :
    HashBound (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
      (mlSource := source) (P := P) setup checks representation created selected pairs publicKey challenge) work) cap := by
  intro before
  exact bounded.simulateQ_run_of_step
    (fun query counted current => by
      simpa only [counted, ite_true] using
        trusted_core_hash setup checks representation created selected pairs publicKey challenge query current)
    (fun query uncounted current => by
      simpa only [uncounted, ite_false] using
        trusted_core_hash setup checks representation created selected pairs publicKey challenge query current) before

/-- The actual quiet constructor block remains hash-free after owner/environment reconstruction and trusted source interpretation. -/
theorem create_core_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
      (P := P) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId) id) 0 := by
  intro before
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock,
    StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  exact trusted_program_hash setup checks representation created selected pairs publicKey challenge _ 0
    (create_frontend_hash setup edPin mlPin keyId _ _) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.create_frontend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.create_frontend_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trusted_core_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trusted_core_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trusted_program_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.trusted_program_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.create_core_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.create_core_hash
