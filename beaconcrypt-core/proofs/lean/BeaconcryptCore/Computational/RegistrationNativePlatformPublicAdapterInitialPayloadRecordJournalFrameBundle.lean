-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicOwners
/-! Actual effectful Bundle and public owner repacking preserve the fine record-journal quotient, including all source scalar draws, signing receipts and writer failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon
variable {n : Nat} {I E KemSK Auxiliary A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem legacy_frame (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A) (framed : Frame work) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation work) :=
  interpret_frame implementation work framed

theorem encoder_frame (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (view : registration.InitView) :
    Frame (RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := Auxiliary) writer view) :=
  external_frame _

attribute [local irreducible] PqxdhJointGapDh.sampleScalar RegistrationNativePlatformBeaconPublication.begin

/-- The entire actual dynamic writer program derives its journal frame from the literal source callbacks. -/
theorem bundle_frame (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    Frame (RegistrationNativePlatformGenericBundle.bundle (Auxiliary := Auxiliary)
      implementation setup source (RegistrationNativePlatformGenericBundle.encoderWith writer) index) := by
  unfold RegistrationNativePlatformGenericBundle.bundle
  apply bind_frame _ _ get_frame
  intro owners
  cases owners[index]? with
  | none => exact pure_frame _
  | some owner =>
    dsimp only
    cases owner.phase <;> dsimp only
    all_goals first
      | exact pure_frame _
      | apply bind_frame _ _ (legacy_frame _ _ (sample_frame _))
      | apply bind_frame _ _ (pure_frame _)
    all_goals intro oneTime
    all_goals
      apply bind_frame _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePublication.begin _
        (fun query => legacy_frame _ _ (outgoing_frame setup index owner query))
        _ (fun view => encoder_frame writer view) _ _ _ _)
      intro published
      cases published with
      | fail error | div => exact pure_frame _
      | ok result => cases result with
        | Err previous => exact pure_frame _
        | Ok finished =>
          apply bind_frame _ _ (legacy_frame _ _ (modify_frame _))
          intro changed
          exact bind_frame _ _ (legacy_frame _ _ (effect_frame _)) (fun _ => pure_frame _)

/-- Public owner restoration and repacking retain every reply and every non-journal environment field. -/
theorem execute_frame (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (work : RegistrationNativePlatformGenericBundle.M source Auxiliary m A) (framed : Frame work) :
    Frame (RegistrationNativePlatformPublicOwners.executeLocal selected publicPrekey work) := by
  intro owners env
  have same := congrArg (Functor.map (fun result =>
    ((result.1.1, RegistrationNativePublicOwners.pack selected publicPrekey result.1.2), result.2)))
    (framed (owners.map RegistrationNativePublicOwners.restore) env)
  simpa only [RegistrationNativePlatformPublicOwners.executeLocal, StateT.run, Functor.map_map, observe] using same

/-- Actual public Create retains the native original samplers and owner allocation under the same quotient. -/
theorem create_frame (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Frame (RegistrationNativePlatformPublicOwners.create (Auxiliary := Auxiliary) implementation setup source selected publicPrekey edPin mlPin keyId) :=
  execute_frame selected publicPrekey _
    (legacy_frame _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.create_frame setup edPin mlPin keyId))

/-- Actual public Bundle retains arbitrary caller writer effects through the complete source publication. -/
theorem public_bundle_frame (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding) (index : Nat) :
    Frame (RegistrationNativePlatformPublicOwners.bundle (Auxiliary := Auxiliary) implementation writer setup source selected publicPrekey index) :=
  execute_frame selected publicPrekey _ (bundle_frame implementation writer setup index)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.legacy_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.legacy_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.encoder_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.encoder_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.bundle_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.bundle_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.execute_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.execute_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.create_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.create_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.public_bundle_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBundle.public_bundle_frame
