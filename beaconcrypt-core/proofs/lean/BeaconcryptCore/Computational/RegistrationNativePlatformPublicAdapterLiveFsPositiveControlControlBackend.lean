-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBackend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource
/-! The actual configured classical Server callbacks retain their original uniform scalar, conversions and variable-DH replies. Their H journal and masks remain in the full reached state, while the exact reply and auxiliary projection permits the original control laws to be reused without a callback-success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual Server generation retains the original scalar distribution and its genuine reached ephemeral auxiliary value. -/
theorem control_old_generate {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
    (word : RegistrationNativeSecretWord.Word) (before : StateH n source Unit Unit) :
    let cfg := controlRuntime initial prepared
    Prod.map id (fun state : StateH n source Unit Unit => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed (.generate .ServerEphemeral, word)).run before) =
      (fun scalar => (.Some (PqxdhRootTableInitialization.rootArray
        (cfg.setup.dh.publicKey scalar)), (⟨some scalar⟩ : RegistrationServerRoleBackend.State))) <$>
          PqxdhJointGapDh.sampleScalar := by
  dsimp only
  let cfg := controlRuntime initial prepared
  have actual := server_old_backend_output cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed world stop (.generate .ServerEphemeral) word before
  exact actual.trans (congrArg
    (fun work : StateT RegistrationServerRoleBackend.State ProbComp (core.option.Option (Array U8 32#usize)) =>
      work.run before.1.1.server.world.auxiliary)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.generate
      controlTag controlHmac initial.created.seed))

/-- Actual public-key conversion returns the same original key and keeps the reached auxiliary state. -/
theorem control_old_convert_public {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
    (key : Array U8 32#usize) (word : RegistrationNativeSecretWord.Word) (before : StateH n source Unit Unit) :
    let cfg := controlRuntime initial prepared
    Prod.map id (fun state : StateH n source Unit Unit => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed (.convertPublic key, word)).run before) =
      pure (.Some key, before.1.1.server.world.auxiliary) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  exact (server_old_backend_output cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed world stop (.convertPublic key) word before).trans
    (congrArg (fun work : StateT RegistrationServerRoleBackend.State ProbComp (core.option.Option (Array U8 32#usize)) =>
      work.run before.1.1.server.world.auxiliary)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.convert_public
        controlTag controlHmac initial.created.seed key))

/-- Actual local identity conversion succeeds through the original control backend while retaining its auxiliary state. -/
theorem control_old_convert_secret {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
    (word : RegistrationNativeSecretWord.Word) (before : StateH n source Unit Unit) :
    let cfg := controlRuntime initial prepared
    Prod.map id (fun state : StateH n source Unit Unit => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed (.convertSecret .LocalIdentity, word)).run before) =
      pure (true, before.1.1.server.world.auxiliary) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  exact (server_old_backend_output cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed world stop (.convertSecret .LocalIdentity) word before).trans
    (congrArg (fun work : StateT RegistrationServerRoleBackend.State ProbComp Bool =>
      work.run before.1.1.server.world.auxiliary)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.convert_secret
        controlTag controlHmac initial.created.seed))

/-- Actual static DH returns the original nonconstant control word from the same Server startup seed and peer key. -/
theorem control_old_static_dh {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
    (key : Array U8 32#usize) (word : RegistrationNativeSecretWord.Word) (before : StateH n source Unit Unit) :
    let cfg := controlRuntime initial prepared
    Prod.map id (fun state : StateH n source Unit Unit => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed (.dh ⟨.LocalIdentity, key⟩, word)).run before) =
      pure (.Some (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
        initial.created.seed key), before.1.1.server.world.auxiliary) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  exact (server_old_backend_output cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed world stop (.dh ⟨.LocalIdentity, key⟩) word before).trans
    (congrArg (fun work : StateT RegistrationServerRoleBackend.State ProbComp (core.option.Option (Array U8 32#usize)) =>
      work.run before.1.1.server.world.auxiliary)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.static_dh
        controlTag controlHmac initial.created.seed key))

/-- Actual ephemeral DH uses the scalar in the actual reached auxiliary state and preserves that same state. -/
theorem control_old_ephemeral_dh {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)
    (scalar : PqxdhJointGapDh.ScalarBytes) (key : Array U8 32#usize)
    (word : RegistrationNativeSecretWord.Word) (before : StateH n source Unit Unit)
    (stored : before.1.1.server.world.auxiliary = ⟨some scalar⟩) :
    let cfg := controlRuntime initial prepared
    Prod.map id (fun state : StateH n source Unit Unit => state.1.1.server.world.auxiliary) <$>
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed (.dh ⟨.ServerEphemeral, key⟩, word)).run before) =
      pure (.Some (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
        scalar key), before.1.1.server.world.auxiliary) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  refine (server_old_backend_output cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed world stop (.dh ⟨.ServerEphemeral, key⟩) word before).trans ?_
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.callbacks
    controlTag controlHmac initial.created.seed (.dh ⟨.ServerEphemeral, key⟩)).run
    before.1.1.server.world.auxiliary = _
  rw [stored]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.ephemeral_dh
    controlTag controlHmac initial.created.seed scalar key

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_generate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_static_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_static_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_convert_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_convert_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_ephemeral_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_old_ephemeral_dh
