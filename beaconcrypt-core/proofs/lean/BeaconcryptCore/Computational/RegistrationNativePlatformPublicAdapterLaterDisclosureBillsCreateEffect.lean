-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsTrustedEffect
/-! The actual archival Create callback retains raw pin parsing and every constructor refusal. Parsing and entry-state restoration are pure; all effect allowances come from the actual constructor core and the original key-generation sampler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Complete actual Create derives its coin, hash and owner-allocation fees while keeping all raw Ed/ML pin parsing failures and native states. -/
theorem quiet_create_effect (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (kind : PqxdhRecordLiftInterface.EffectKind) (edPin mlPin : Slice U8) (keyId : U64)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks representation created selected pairs
      publicKey challenge writer (.inl (.inr (.create edPin mlPin keyId))) trivial).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = kind)
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill (32 + qKeygen) kind) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, isQueryBoundP_map_iff]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet]
  split
  · simp only [StateT.run_map, isQueryBoundP_map_iff]
    exact create_core_effect setup checks representation created selected pairs publicKey challenge qKeygen keygenBound kind _ _ _ _
  · trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.quiet_create_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.quiet_create_effect
