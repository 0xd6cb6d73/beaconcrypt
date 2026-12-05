-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietPost
/-! The complete original Finish AST composes actual preparation, saved-owner agreement and post-processing. Its final source commit retains the reached World, platform, provider, root cache and observations without any caller method or source invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhKemIndCca
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire) (rootIndex index : Nat) (packet : Option registration.ResponsePacket)

/-- Every actual Finish interface query uses its precise original source callback. -/
theorem finish_handler_quiet
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((finishHandlerH setup selected pairs publicKey challenge exposed wire rootIndex index packet query).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  rcases query with ⟨⟩ | ⟨owner, oneTime, request⟩
  · exact prepare_finish_quiet setup index packet owners env state
  · cases request with
    | inl request => exact beacon_driver_quiet setup selected pairs publicKey challenge exposed owner oneTime rootIndex request owners env state
    | inr ready => exact beacon_post_quiet setup wire index owner ready owners env state

/-- Full actual Finish runs the unchanged client AST and commits local fields onto its reached state. -/
theorem finish_observed_quiet (state : List (Option Handle) × StateH n source P KemSK) :
    ((finishObservedH setup selected pairs publicKey challenge exposed wire rootIndex index packet).run state).AllQueriesSatisfy NonReveal := by
  apply beacon_observed_quiet
  intro owners env before
  exact quiet_simulate_run3 _ (fun _ => True)
    (fun query _ => finish_handler_quiet setup selected pairs publicKey challenge exposed wire rootIndex index packet query)
    _ (all_queries _) owners env before

/-- The actual public Finish wrapper returns its exact observations and reached persistent state. -/
theorem finish_quiet (state : StateH n source P KemSK) :
    ((finishH setup selected pairs publicKey challenge exposed wire rootIndex index packet).run state).AllQueriesSatisfy NonReveal :=
  observed_run_quiet _ (finish_observed_quiet setup selected pairs publicKey challenge exposed wire rootIndex index packet) state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_handler_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_handler_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_observed_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_observed_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_quiet
