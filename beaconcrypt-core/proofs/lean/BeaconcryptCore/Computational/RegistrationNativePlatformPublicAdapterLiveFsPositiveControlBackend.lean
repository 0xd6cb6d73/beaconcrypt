-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlServerRoot
/-! Actual classical H callbacks have exactly the original backend reply and auxiliary-state law in every cell World. This projection forgets only unrelated reached coordinates; actual support preimages continue to carry the full H poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (seed : PqxdhJointIdentity.IdentitySeed)

/-- Actual full classical H callbacks project to the same original backend reply and reached auxiliary state in every World. -/
theorem primitive_backend_output (world : CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (fun state : StateH n source P KemSK => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((primitiveOtherH setup checks representation seed query).run before) =
      (RegistrationNativeKemBackend.serverOther setup checks representation seed query).run
        before.1.1.server.world.auxiliary := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, simulateQ_map,
    coins_eval_world, Functor.map_map]
  change id <$> _ = _
  exact id_map _

/-- Every actual supported complete H callback retains its own original backend reply and auxiliary poststate witness. -/
theorem primitive_backend_supported (world : CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((primitiveOtherH setup checks representation seed query).run before))) :
    (result.1, result.2.1.1.server.world.auxiliary) ∈ support
      ((RegistrationNativeKemBackend.serverOther setup checks representation seed query).run
        before.1.1.server.world.auxiliary) := by
  rw [← primitive_backend_output setup checks representation seed world stop query before, support_map]
  exact ⟨result, supported, rfl⟩

private noncomputable def classicalCall (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (word : RegistrationNativeSecretWord.Word) :
    QueryImpl RegistrationNativeKemInterface.OtherSpec
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .convertPublic key => serverOldH setup checks representation seed selected pairs publicKey challenge exposed (.convertPublic key, word)
  | .convertSecret role => serverOldH setup checks representation seed selected pairs publicKey challenge exposed (.convertSecret role, word)
  | .generate role => serverOldH setup checks representation seed selected pairs publicKey challenge exposed (.generate role, word)
  | .dh request => serverOldH setup checks representation seed selected pairs publicKey challenge exposed (.dh request, word)

private def journalState (request : RegistrationAgreementExecutor.Request) (before : StateH n source P KemSK) :
    StateH n source P KemSK :=
  let native := maskNativeH before.1.1
  ((maskNativeH {native with server := {native.server with world :=
    {native.server.world with requests := native.server.world.requests ++ RegistrationWorldAgreement.recorded request}}},
    before.1.2), before.2)

private noncomputable def classicalPrimitive (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (word : RegistrationNativeSecretWord.Word) :
    QueryImpl RegistrationNativeKemInterface.OtherSpec
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .convertPublic key => simulateQ (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.convertPublic key, word))
  | .convertSecret role => simulateQ (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.convertSecret role, word))
  | .generate role => simulateQ (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.generate role, word))
  | .dh request => simulateQ (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.dh request, word))

private theorem classical_primitive (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (word : RegistrationNativeSecretWord.Word)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    classicalPrimitive (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed word query =
      primitiveOtherH setup checks representation seed query := by
  cases query with
  | convertPublic key => exact simulateQ_spec_query (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed) (Sum.inl (Sum.inl (.convertPublic key)))
  | convertSecret role => exact simulateQ_spec_query (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed) (Sum.inl (Sum.inl (.convertSecret role)))
  | generate role => exact simulateQ_spec_query (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed) (Sum.inl (Sum.inl (.generate role)))
  | dh request => exact simulateQ_spec_query (serverKernelH (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed) (Sum.inl (Sum.inl (.dh request)))

private theorem classical_body (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (word : RegistrationNativeSecretWord.Word)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    classicalCall (n := n) (source := source) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed word query =
      (serverRequestH query.primitive.toRequest >>= fun _ =>
        classicalPrimitive setup checks representation seed selected pairs publicKey challenge exposed word query) := by
  cases query <;> rfl

/-- The original Server journal Get/Put commits its full actual masked state before the primitive call. -/
theorem server_journal_run (request : RegistrationAgreementExecutor.Request) (before : StateH n source P KemSK) :
    (serverRequestH request).run before = pure ((), journalState request before) := by
  simp only [serverRequestH, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run, pure_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run]
  rfl

private theorem classical_run (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (word : RegistrationNativeSecretWord.Word)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK) :
    (classicalCall setup checks representation seed selected pairs publicKey challenge exposed word query).run before =
      (primitiveOtherH setup checks representation seed query).run (journalState query.primitive.toRequest before) := by
  rw [classical_body, classical_primitive, StateT.run_bind, server_journal_run]
  simp only [pure_bind]

/-- Actual ordinary Server classical dispatch retains its original pre-call journal and masks while projecting to the same backend law. -/
theorem server_old_backend_output (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) :
    Prod.map id (fun state : StateH n source P KemSK => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((classicalCall setup checks representation seed selected pairs publicKey challenge exposed word query).run before) =
      (RegistrationNativeKemBackend.serverOther setup checks representation seed query).run
        before.1.1.server.world.auxiliary := by
  rw [classical_run setup checks representation seed selected pairs publicKey challenge exposed word query before]
  exact primitive_backend_output setup checks representation seed world stop query _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_backend_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_backend_output

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_backend_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_backend_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_journal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_journal_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_backend_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_backend_output
