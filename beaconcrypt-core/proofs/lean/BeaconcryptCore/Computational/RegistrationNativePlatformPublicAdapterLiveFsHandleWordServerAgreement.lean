-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives
/-! Actual Server agreement driving keeps its persistent request journal and original classical and private KEM routing. The root-reference driver intercepts root completion and records its opaque handle and snapshots through the existing live root leaf. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open PqxdhKemIndCca
section ServerAgreement
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Classical agreement leaves use the actual role backend; private KEM leaves use the early provider. The root-reference driver intercepts the root branch before this ordinary routing. -/
noncomputable def serverKernelH :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl (.inl query) => primitiveOtherH setup checks representation seed query
  | .inl (.inr query) => kemProviderH setup selected pairs publicKey challenge exposed (.inr query)
  | .inr _ => pure .None

/-- The original Server agreement Get/Put boundary precedes every primitive, including a root request whose recorded journal extension is empty. -/
noncomputable def serverRequestH (request : RegistrationAgreementExecutor.Request) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit := do
  let before ← getNativeH
  putNativeH { before with server := { before.server with world :=
    { before.server.world with requests := before.server.world.requests ++ RegistrationWorldAgreement.recorded request } } }

/-- The Server request journal is committed before the actual primitive call and its saved root snapshot. -/
noncomputable def serverOldH :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query => do
  serverRequestH query.1
  simulateQ (serverKernelH setup checks representation seed selected pairs publicKey challenge exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)

/-- The unchanged root-reference driver uses the actual root-presence handle leaf and preserves the per-call observation list around every other primitive. -/
noncomputable def serverDriverH (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (OM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => do
      liftObservedH (serverRequestH (.root
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)))
      rootProgramH setup.hmac rootIndex query
  | .inr query => liftObservedH
      (serverOldH setup checks representation seed selected pairs publicKey challenge exposed query)

end ServerAgreement
#guard_full_output_values serverKernelH includes [primitiveOtherH, kemProviderH]
#guard_full_output_values serverKernelH excludes [rootLeafH]
#guard_full_output_values serverDriverH includes [rootProgramH, serverRequestH]
#guard_full_output_values serverOldH includes [
  RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRequestH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRequestH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverOldH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverOldH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH
