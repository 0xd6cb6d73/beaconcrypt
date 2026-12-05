-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSampleOutputs
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBeaconRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
/-! The actual tagged Create body exposes its original two draws and two callback suffixes. Both local states and the complete reached handle state are retained until the original fresh-state commit. These are computation equations, not assumptions that a complete client succeeds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open PqxdhSecretInputKdf (RootOutput HmacSha512)

private def createQuery (n : Nat) : OracleComp (RegistrationNativeBeaconFrontend.Trusted n Unit)
    (Nat × PqxdhKemIndCca.MlKem768PublicKey) :=
  (RegistrationNativeBeaconFrontend.Trusted n Unit).query (.inr (.inr (.inl .create)))

private theorem createQuery_simulate {n : Nat} {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n Unit) m) :
    simulateQ implementation (createQuery n) = implementation (.inr (.inr (.inl .create))) :=
  simulateQ_spec_query implementation _

private def ownerQuery (n : Nat) (keyId : U64) (edPin : Array U8 32#usize) :
    OracleComp (RegistrationNativeBeaconFrontend.Trusted n Unit) Nat :=
  (RegistrationNativeBeaconFrontend.Trusted n Unit).query (.inl (.inr (.appendOwner keyId edPin .fresh)))

private theorem ownerQuery_simulate {n : Nat} {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n Unit) m)
    (keyId : U64) (edPin : Array U8 32#usize) :
    simulateQ implementation (ownerQuery n keyId edPin) = implementation (.inl (.inr (.appendOwner keyId edPin .fresh))) :=
  simulateQ_spec_query implementation _

private theorem coin_simulate {n : Nat} {m : Type → Type} [Monad m] [LawfulMonad m] {A : Type}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n Unit) m) (work : ProbComp A) :
    simulateQ implementation (simulateQ RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.coin work) =
      simulateQ (fun coin => implementation (.inl (.inl coin))) work :=
  (QueryImpl.simulateQ_compose implementation
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.coin work).symm.trans
    (congrArg (fun handler => simulateQ handler work)
      (funext (fun coin => simulateQ_spec_query implementation (.inl (.inl coin)))))

/-- Tagged Create keeps the original identity/scalar draws, actual KEM/allocation callbacks and complete reached-state commit. -/
theorem create_tagged_run {n : Nat} {P : Type} (tag : RootOutput) (hmac : HmacSha512)
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac))
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Unit))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P Unit) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac
    let native := maskNativeH before.1.1
    let owners := native.beacons
    let env := envPartH native.server.world
    let trusted := trustedCreateH setup checks representation created selected pairs publicKey challenge
    (createH setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before =
      (fun actual => (actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2)) <$>
      ((simulateQ trusted (do
        let identity ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.coin (n := n)) PqxdhJointIdentity.sampleSeed
        let prekey ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.coin (n := n)) PqxdhJointGapDh.sampleScalar
        let born : Nat × PqxdhKemIndCca.MlKem768PublicKey ← createQuery n
        let worldOwner : Nat ← ownerQuery n keyId edPin
        pure ((.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source
          ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner]), env))).run
            ((native, before.1.2), before.2)) := by
  simp only [createH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run]
  dsimp only [RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run]
  have shaped := RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.create_run (n := n) hmac
    edPin mlPin keyId (maskNativeH before.1.1).beacons (envPartH (maskNativeH before.1.1).server.world)
  dsimp only [StateT.run] at shaped
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.create_program, shaped]
  rfl

/-- The same complete Create run exposes actual stateful callbacks in their original source order. -/
theorem create_tagged_callbacks_run {n : Nat} {P : Type} (tag : RootOutput) (hmac : HmacSha512)
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac))
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Unit))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P Unit) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac
    let native := maskNativeH before.1.1
    let owners := native.beacons
    let env := envPartH native.server.world
    let trusted := trustedCreateH setup checks representation created selected pairs publicKey challenge
    (createH setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before =
      (fun actual => (actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2)) <$>
      ((do
        let identity ← simulateQ (fun coin => trusted (.inl (.inl coin))) PqxdhJointIdentity.sampleSeed
        let prekey ← simulateQ (fun coin => trusted (.inl (.inl coin))) PqxdhJointGapDh.sampleScalar
        let born : Nat × PqxdhKemIndCca.MlKem768PublicKey ← trusted (.inr (.inr (.inl .create)))
        let worldOwner : Nat ← trusted (.inl (.inr (.appendOwner keyId edPin .fresh)))
        pure ((.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source
          ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner]), env) : HM (n := n) (source := source) (P := P) (KemSK := Unit)
          ((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × EnvH)).run
            ((native, before.1.2), before.2)) := by
  dsimp only
  rw [create_tagged_run]
  simp only [simulateQ_bind, createQuery_simulate, ownerQuery_simulate, simulateQ_pure, coin_simulate]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_tagged_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_tagged_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_tagged_callbacks_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_tagged_callbacks_run
