-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsFrame
/-! The actual Server journal, Server agreement and Beacon kernels preserve private root-reference fields through their original primitive ASTs. Concrete backend, KEM and charged coin facts discharge the local structural induction internally. -/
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

/-- The actual request journal update preserves root references and receipts for every request constructor. -/
theorem server_request_frame (request : RegistrationAgreementExecutor.Request)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((serverRequestH request).run before)) : ReferenceFrame before result.2 := by
  simp only [serverRequestH, StateT.run_bind, get_native_run, pure_bind, put_native_run, mem_support_pure_iff] at supported
  exact supported.symm ▸ ⟨rfl, rfl, rfl, rfl⟩

/-- Every actual Server agreement kernel leaf preserves the literal private root-reference fields. -/
theorem server_kernel_frame {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverKernelH setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    ReferenceFrame before result.2 := by
  rcases query with (other | kem) | rootQuery
  · exact primitive_other_frame setup checks representation seed other before result supported
  · exact kem_frame setup selected pairs publicKey challenge exposed (.inr kem) before result supported
  · simp only [serverKernelH, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ referenceFrame_refl before

/-- Every actual ordinary Server agreement call preserves the root invariant fields through its journal and primitive AST. -/
theorem server_old_frame {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverOldH setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    ReferenceFrame before result.2 := by
  simp only [serverOldH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨journal, first, rest⟩ := supported
  exact referenceFrame_trans before journal.2 result.2
    (server_request_frame query.1 before journal first)
    (simulate_frame (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
      (server_kernel_frame setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query) journal.2 result rest)

/-- The actual masked Beacon sampler preserves reference fields while retaining its original charged World coin effects. -/
theorem beacon_coins_frame (query : unifSpec.Domain) (before : StateH n source P KemSK)
    (result : unifSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((beaconCoinsH query).run before)) : ReferenceFrame before result.2 :=
  finish_frame (worldWorkH (effectsH (.inl query))) before result
    (fun actual first => world_frame _ before actual first) supported

/-- Every concrete Beacon agreement kernel branch preserves references with its original saved owner and one-time scalar. -/
theorem beacon_kernel_frame {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime query).run before)) :
    ReferenceFrame before result.2 := by
  rcases query with (other | kem) | rootQuery
  · exact simulate_frame beaconCoinsH beacon_coins_frame _ before result supported
  · exact kem_frame setup selected pairs publicKey challenge exposed (.inr kem) before result supported
  · simp only [beaconKernelH, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ referenceFrame_refl before

/-- Any actual Server kernel primitive AST preserves reference fields, with its concrete handler fact discharged internally. -/
theorem server_kernel_program_frame {I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed) work).run before)) :
    ReferenceFrame before result.2 :=
  simulate_frame (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
    (server_kernel_frame setup checks representation seed selected pairs publicKey challenge exposed) work before result supported

/-- Any actual Beacon kernel primitive AST preserves reference fields with the original owner, scalar and charged coin effects. -/
theorem beacon_kernel_program_frame {I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime) work).run before)) :
    ReferenceFrame before result.2 :=
  simulate_frame (beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime)
    (beacon_kernel_frame setup selected pairs publicKey challenge exposed owner oneTime) work before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_old_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_old_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_request_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_request_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_kernel_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_kernel_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_coins_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_coins_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_kernel_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_kernel_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_kernel_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_kernel_program_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_kernel_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_kernel_program_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_old_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_request_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.primitive_other_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_frame]
