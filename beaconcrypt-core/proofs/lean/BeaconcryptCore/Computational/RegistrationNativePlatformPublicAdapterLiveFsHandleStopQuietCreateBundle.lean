-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietNative
/-! The actual Create and Bundle programs interpret their original frontend ASTs through pure work, shared World effects and source providers/writers. Their complete local/persistent state joins are preserved, including every failed outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhKemIndCca
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Every actual trusted constructor leaf is quiet, including all internally excluded KEM branches. -/
theorem trusted_create_quiet (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((trustedCreateH setup checks representation created selected pairs publicKey challenge query).run state).AllQueriesSatisfy NonReveal := by
  rcases query with query | query
  · exact finish_native_quiet _ (world_quiet _ (effects_quiet _)) state
  · rcases query with query | query
    · exact primitive_other_quiet setup checks representation created.seed query state
    · rcases query with query | query
      · cases query with
        | create => exact kem_quiet setup selected pairs publicKey challenge false (.inr (.inl .create)) state
        | reveal handle => exact kem_quiet setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) state
        | decapsulate handle ciphertext => exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_pure _ _

/-- The entire actual Create AST and reached-state local commit are quiet. -/
theorem create_quiet (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (state : StateH n source P KemSK) :
    ((createH setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run state).AllQueriesSatisfy NonReveal := by
  apply beacon_lens_quiet
  intro owners env before
  exact quiet_simulate_run _ (fun _ => True)
    (fun query _ => trusted_create_quiet setup checks representation created selected pairs publicKey challenge query)
    _ (all_queries _) before

/-- The actual Bundle handler preserves both trusted effects and configured writer effects. -/
theorem bundle_handler_quiet
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((bundleHandlerH setup checks representation created selected pairs publicKey challenge writer query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl request => exact trusted_create_quiet setup checks representation created selected pairs publicKey challenge request state
  | inr request => exact platform_quiet (writer request) state

/-- The complete actual Bundle source program retains its dynamic callbacks and local-state commit. -/
theorem bundle_quiet
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (state : StateH n source P KemSK) :
    ((bundleH setup checks representation created selected pairs publicKey challenge writer index).run state).AllQueriesSatisfy NonReveal := by
  apply beacon_lens_quiet
  intro owners env before
  exact quiet_simulate_run _ (fun _ => True)
    (fun query _ => bundle_handler_quiet setup checks representation created selected pairs publicKey challenge writer query)
    _ (all_queries _) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.trusted_create_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.trusted_create_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.create_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.create_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.bundle_handler_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.bundle_handler_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.bundle_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.bundle_quiet
