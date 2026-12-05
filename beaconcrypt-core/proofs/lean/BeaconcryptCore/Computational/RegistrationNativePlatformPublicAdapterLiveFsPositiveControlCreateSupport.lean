-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCreateRun
/-! The original control source preparation is total independently of its setup data. This permits support to be composed through the actual Runtime and original identity/scalar draws without a setup-equality, successful-callback or state-purity premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open PqxdhSecretInputKdf (RootOutput)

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

private noncomputable def birthH {n : Nat} {P E I : Type} {base : OracleSpec I}
    [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P Unit E base) : HM (n := n) (source := source) (P := P) (KemSK := Unit)
      (Nat × PqxdhKemIndCca.MlKem768PublicKey) :=
  trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
    cfg.challenge (.inr (.inr (.inl .create)))

private noncomputable def ownerH {n : Nat} {P E I : Type} {base : OracleSpec I}
    [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P Unit E base) (keyId : U64) (edPin : Array U8 32#usize) :
    HM (n := n) (source := source) (P := P) (KemSK := Unit) Nat :=
  trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
    cfg.challenge (.inl (.inr (.appendOwner keyId edPin .fresh)))

/-- With the original control source, arbitrary setup data retains both original draws and the actual constructor suffix. -/
theorem control_create_program {n : Nat} {I Auxiliary : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base Unit)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run owners).run env = (do
      let identity ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.coin (n := n)) PqxdhJointIdentity.sampleSeed
      let prekey ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.coin (n := n)) PqxdhJointGapDh.sampleScalar
      let born ← createQuery n
      let worldOwner ← ownerQuery n keyId edPin
      pure ((.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner setup source
        ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner]), env)) := by
  rw [RegistrationNativeBeaconBirth.create_program,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate.prepare_run]
  simp only [bind_assoc, pure_bind]
  congr 1

/-- The same complete Create run exposes actual stateful callbacks in their original source order. -/
theorem control_create_run {n : Nat} {P E I : Type} {base : OracleSpec I}
    [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P Unit E base)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P Unit) :
    let setup := cfg.setup
    let native := maskNativeH before.1.1
    let owners := native.beacons
    let env := envPartH native.server.world
    let trusted := trustedCreateH setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    (createH setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId).run before =
      (fun actual => (actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2)) <$>
      ((do
        let identity ← simulateQ (fun coin => trusted (.inl (.inl coin))) PqxdhJointIdentity.sampleSeed
        let prekey ← simulateQ (fun coin => trusted (.inl (.inl coin))) PqxdhJointGapDh.sampleScalar
        let born : Nat × PqxdhKemIndCca.MlKem768PublicKey ← birthH cfg
        let worldOwner : Nat ← ownerH cfg keyId edPin
        pure ((.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner
          cfg.setup source
          ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner]), env) : HM (n := n) (source := source) (P := P) (KemSK := Unit)
          ((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × EnvH)).run
            ((native, before.1.2), before.2)) := by
  simp only [createH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run]
  dsimp only [RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run]
  have shaped := control_create_program (n := n) cfg.setup edPin mlPin keyId
    (maskNativeH before.1.1).beacons (envPartH (maskNativeH before.1.1).server.world)
  dsimp only [StateT.run] at shaped
  rw [shaped]
  simp only [simulateQ_bind, createQuery_simulate, ownerQuery_simulate, simulateQ_pure, coin_simulate]
  rfl


/-- Any chosen original Beacon identity seed occurs in a supported complete actual Create result. -/
theorem create_seed_supported {n : Nat} {P E I : Type} {base : OracleSpec I}
    [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P Unit E base) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P Unit) (seed : RootOutput) :
    ∃ prekey born worldOwner after,
      (.ok (some before.1.1.beacons.length), after) ∈ support
        (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
          ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
            cfg.challenge edPin mlPin keyId).run before)) ∧
      after.1.1.beacons = before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner cfg.setup source
        ⟨⟨edPin, keyId⟩, mlPin⟩ seed prekey born worldOwner] := by
  obtain ⟨seedAfter, seeded⟩ := trusted_seed_supported cfg world stop
    ((maskNativeH before.1.1, before.1.2), before.2) seed
  obtain ⟨prekeyAfter, scalar⟩ := trusted_sample_supported cfg world stop
    PqxdhJointGapDh.sampleScalar seedAfter (List.Vector.replicate 32 0)
    (mem_support_uniformSample PqxdhJointGapDh.ScalarBytes)
  obtain ⟨⟨born, bornAfter⟩, generated⟩ := OracleComp.support_nonempty
    (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge (.inr (.inr (.inl .create)))).run prekeyAfter))
  obtain ⟨⟨worldOwner, reached⟩, allocated⟩ := OracleComp.support_nonempty
    (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge (.inl (.inr (.appendOwner keyId edPin .fresh)))).run bornAfter))
  refine ⟨List.Vector.replicate 32 0, born, worldOwner,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
      (before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner cfg.setup source
        ⟨⟨edPin, keyId⟩, mlPin⟩ seed (List.Vector.replicate 32 0) born worldOwner])
      (envPartH (maskNativeH before.1.1).server.world) reached, ?_, rfl⟩
  rw [control_create_run cfg]
  simp only [simulateQ_map, StateT.run_bind, simulateQ_bind, support_map, Set.mem_image, mem_support_bind_iff]
  refine ⟨(((.ok (some before.1.1.beacons.length), before.1.1.beacons ++
    [RegistrationNativeBeaconBirth.owner cfg.setup source ⟨⟨edPin, keyId⟩, mlPin⟩
      seed (List.Vector.replicate 32 0) born worldOwner]),
      envPartH (maskNativeH before.1.1).server.world), reached),
      ⟨(seed, seedAfter), seeded, (List.Vector.replicate 32 0, prekeyAfter), scalar, ?_⟩, rfl⟩
  refine ⟨(born, bornAfter), generated, (worldOwner, reached), allocated, ?_⟩
  simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_create_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_seed_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_seed_supported
