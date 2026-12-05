-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsAcceptRetain
/-! Actual authentication and Current side operations preserve private root-reference fields while retaining their original native, platform and shared-hash effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

private theorem simulate_frame {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (step : ∀ query state, ∀ actual ∈ support ((impl query).run state), ReferenceFrame state actual.2)
    (work : OracleComp spec Value) (before : StateH n source P KemSK)
    (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) : ReferenceFrame before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ referenceFrame_refl before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact referenceFrame_trans before actual.2 result.2 (step query before actual first)
        (ih actual.1 actual.2 result rest)

private theorem finish_frame {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (framed : ∀ actual ∈ support (work.run before), ReferenceFrame before actual.2)
    (supported : result ∈ support ((finishNativeH work).run before)) : ReferenceFrame before result.2 := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact referenceFrame_trans before actual.2 _ (framed actual first) (mask_frame actual.2)

/-- Original authentication callbacks preserve references through the actual World hash and pure signature verification branches. -/
theorem authentication_callbacks_frame (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((authenticationCallbacksH crypto verify query).run before)) :
    ReferenceFrame before result.2 := by
  cases query with
  | hash request =>
      simp only [authenticationCallbacksH, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨hashed, first, rfl⟩ := supported
      exact world_frame _ before hashed first
  | mldsa request =>
      simp only [authenticationCallbacksH, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ referenceFrame_refl before
  | ed25519 request =>
      simp only [authenticationCallbacksH, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ referenceFrame_refl before

/-- The complete original authentication executor and its final mask preserve all private reference fields. -/
theorem authentication_frame (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × StateH n source P KemSK)
    (supported : result ∈ support ((authenticateH crypto verify pin packet).run before)) : ReferenceFrame before result.2 :=
  finish_frame (simulateQ (authenticationCallbacksH crypto verify) (RegistrationAuthenticationExecutor.begin pin packet)) before result
    (fun actual first => simulate_frame (authenticationCallbacksH crypto verify)
      (authentication_callbacks_frame crypto verify) (RegistrationAuthenticationExecutor.begin pin packet) before actual first) supported

/-- Every actual Current side request preserves references, including stateful authentication and platform reservation. -/
theorem server_side_frame {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (reserve : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverSideH setup reserve query).run before)) : ReferenceFrame before.2 result.2.2 := by
  cases query with
  | view =>
      simp only [serverSideH, lift_observed_run, StateT.run_bind, get_native_run,
        StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at supported
      cases supported
      exact ⟨rfl, rfl, rfl, rfl⟩
  | tick =>
      simp only [serverSideH, lift_observed_run, StateT.run_bind, get_native_run, put_native_run,
        pure_bind, map_pure, mem_support_pure_iff] at supported
      cases supported
      exact ⟨rfl, rfl, rfl, rfl⟩
  | pin =>
      simp only [serverSideH, lift_observed_run, StateT.run_bind, get_native_run,
        StateT.run_pure, pure_bind, map_pure, mem_support_pure_iff] at supported
      cases supported
      exact ⟨rfl, rfl, rfl, rfl⟩
  | authenticate pin packet =>
      simp only [serverSideH, lift_observed_run, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact authentication_frame setup.source.crypto source.verify pin packet before.2 actual first
  | reserve =>
      simp only [serverSideH, lift_observed_run, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact platform_frame reserve before.2 actual first

/-- Concrete Current side execution preserves all invariant fields without an authentication or reservation premise. -/
theorem server_side_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (reserve : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((serverSideH setup reserve query).run before)) : InvW setup.hmac result.2.2 :=
  referenceFrame_inv setup.hmac before.2 result.2.2 prior (server_side_frame setup reserve query before result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_callbacks_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_callbacks_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.authentication_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.platform_frame]
