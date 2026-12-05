-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlClientCalls
/-! The original client view masks the current native uniform counter before each low callback. Entered registration controllers already apply that exact mask, so their complete runs retain the same reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- Actual typed Accept starts with its original tick, whose native getter applies the same mask as the client view, before any later callback or branch. -/
theorem accept_h_mask_input (cfg : Runtime n source P KemSK E base) (index : Nat)
    (exposed : Bool) (packet : registration.InitPacket) (before : StateH n source P KemSK) :
    (acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index packet).run
        ((maskNativeH before.1.1, before.1.2), before.2) =
    (acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index packet).run before := by
  unfold acceptH runObservedH
  simp only [acceptObservedH,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_bind, simulateQ_spec_query, acceptHandlerH, serverSideH]
  rfl

omit [AdapterSealPrimitive.Operations] in
private theorem beacon_work_mask_input {Value : Type}
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Value)
    (before : StateH n source P KemSK) :
    (beaconWorkH work).run ((maskNativeH before.1.1, before.1.2), before.2) =
      (beaconWorkH work).run before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run,
    maskNativeH_idempotent]

/-- Actual Create applies its original entrance mask before sampling or allocating, so the client view's identical prior mask changes no complete outcome. -/
theorem create_h_mask_input (cfg : Runtime n source P KemSK E base)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) :
    (createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge edPin mlPin keyId).run
        ((maskNativeH before.1.1, before.1.2), before.2) =
    (createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge edPin mlPin keyId).run before :=
  beacon_work_mask_input _ before

/-- Actual Bundle's entrance mask retains its entire real writer, owners, environment, provider and reached H effects. -/
theorem bundle_h_mask_input (cfg : Runtime n source P KemSK E base) (owner : Nat)
    (before : StateH n source P KemSK) :
    (bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run
        ((maskNativeH before.1.1, before.1.2), before.2) =
    (bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run before :=
  beacon_work_mask_input _ before

/-- Actual one-use Build applies the same entrance mask before taking a token and retains every outcome's complete reached state. -/
theorem build_h_mask_input (cfg : Runtime n source P KemSK E base) (token : Nat)
    (application : Option (Slice U8)) (before : StateH n source P KemSK) :
    (buildH cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
      token application).run ((maskNativeH before.1.1, before.1.2), before.2) =
    (buildH cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
      token application).run before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run,
    maskNativeH_idempotent]

omit [AdapterSealPrimitive.Operations] in
private theorem beacon_observed_mask_input {Value : Type}
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    (beaconObservedWorkH work).run (observedMask before) =
      (beaconObservedWorkH work).run before := by
  simp only [observedMask,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run,
    maskNativeH_idempotent]

/-- Actual complete Finish applies its original entrance mask while retaining both actual root observations and every reached persistent field. -/
theorem finish_h_mask_input (cfg : Runtime n source P KemSK E base) (index owner : Nat)
    (exposed : Bool) (packet : Option registration.ResponsePacket) (before : StateH n source P KemSK) :
    (finishH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      index owner packet).run ((maskNativeH before.1.1, before.1.2), before.2) =
    (finishH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      index owner packet).run before := by
  have compared := congrArg (fun actual : OracleComp CellSpec
      (RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × StateH n source P KemSK)) =>
      (fun result => ((result.1, result.2.1), result.2.2)) <$> actual)
    (beacon_observed_mask_input
      (simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        index owner packet) RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client)
      ([], before))
  exact compared

/-- Original raw Create with its actual published arrays enters the same masked controller and keeps its full reply, empty observations and reached state. -/
theorem raw_create_mask_input (cfg : Runtime n source P KemSK E base) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
      ((maskNativeH before.1.1, before.1.2), before.2) =
    (lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before := by
  rw [raw_create_run, raw_create_run, create_h_mask_input]

/-- Original raw Bundle maps only its actual reply; its complete entered controller absorbs the identical client view mask. -/
theorem raw_bundle_mask_input (cfg : Runtime n source P KemSK E base) (index parsed owner : Nat)
    (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.bundle owner)))).run
      ((maskNativeH before.1.1, before.1.2), before.2) =
    (lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before := by
  rw [raw_bundle_run, raw_bundle_run, bundle_h_mask_input]

/-- Successful original raw packet parsing reaches the same actual typed Accept tick and retains the exact pre-tick exposure and complete reached state. -/
theorem raw_accept_mask_input (cfg : Runtime n source P KemSK E base) (index parsed : Nat)
    (raw : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice raw) = some packet) (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.accept raw)))).run
      ((maskNativeH before.1.1, before.1.2), before.2) =
    (lowH cfg index parsed (.inl (.inr (.accept raw)))).run before := by
  rw [raw_accept_run cfg index parsed raw packet decoded,
    raw_accept_run cfg index parsed raw packet decoded, accept_h_mask_input]

/-- Original raw Build always enters its token-consuming controller, including application-conversion failure, and absorbs the same prior view mask. -/
theorem raw_build_mask_input (cfg : Runtime n source P KemSK E base) (index parsed token : Nat)
    (payload : Option (Slice U8)) (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.build token payload)))).run
      ((maskNativeH before.1.1, before.1.2), before.2) =
    (lowH cfg index parsed (.inl (.inr (.build token payload)))).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_run]
  simp only [typedH, runObservedH_lift, StateT.run_map, build_h_mask_input]
  rfl

/-- Original raw Finish keeps its actual parsed exposure, canonical decoder and full root observations while absorbing the same prior client view mask. -/
theorem raw_finish_mask_input (cfg : Runtime n source P KemSK E base) (index parsed owner : Nat)
    (raw : Slice U8) (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.finish owner raw)))).run
      ((maskNativeH before.1.1, before.1.2), before.2) =
    (lowH cfg index parsed (.inl (.inr (.finish owner raw)))).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_run]
  exact congrArg (fun work : OracleComp CellSpec
      ((RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × StateH n source P KemSK) =>
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$> work)
    (finish_h_mask_input cfg index owner
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
          (.inl (.inl (parsed, .inl (.inr (.finish owner raw))))))
      (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_h_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_h_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_h_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_h_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_h_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_h_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_build_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_build_mask_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_finish_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_finish_mask_input
