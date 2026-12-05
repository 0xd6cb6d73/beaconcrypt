-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordFinishPrepare
/-! Beacon agreement uses its saved owner's actual scalar and KEM handle, with the journal kept in the local environment until the outer Finish commit. Its root leaf observes the original persistent Native state and does not run the Server journal or mask wrapper. -/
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
section BeaconAgreement
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- Beacon classical sampler coins use their original masked World ambient leaf. -/
noncomputable def beaconCoinsH : QueryImpl unifSpec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  fun query => finishNativeH (worldWorkH (effectsH (.inl query)))

/-- The actual saved owner supplies classical operands; private indexed KEM calls retain the original early provider. -/
noncomputable def beaconKernelH :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl (.inl query) => simulateQ beaconCoinsH (Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)
  | .inl (.inr query) => kemProviderH setup selected pairs publicKey challenge exposed (.inr query)
  | .inr _ => pure .None

/-- Ordinary Beacon agreement updates only its local request journal before running the original primitive AST. -/
noncomputable def beaconOldH :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (BM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query => do
  StateT.lift (modify fun (environment : EnvH) =>
    { environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1 })
  beaconBaseH (liftObservedH (simulateQ
    (beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)))

/-- Root interception preserves local owners/environment and the original persistent pre-call snapshot. -/
noncomputable def beaconDriverH (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (BM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => beaconBaseH (rootProgramH setup.hmac rootIndex query)
  | .inr query => beaconOldH setup selected pairs publicKey challenge exposed owner oneTime query

end BeaconAgreement
#guard_full_output_values beaconKernelH includes [RegistrationNativeKemBackend.beaconOther, kemProviderH]
#guard_full_output_values beaconDriverH includes [rootProgramH]
#guard_full_output_values beaconDriverH excludes [serverRequestH, getNativeH, putNativeH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconOldH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconOldH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH
