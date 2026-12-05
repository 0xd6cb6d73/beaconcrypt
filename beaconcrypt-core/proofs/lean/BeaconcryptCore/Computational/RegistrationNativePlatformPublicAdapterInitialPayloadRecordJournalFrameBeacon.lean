-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
/-! Actual native Beacon constructor, outgoing authentication and record callbacks respect the fine request-journal quotient. All original source samplers, receipt updates and primitive trees are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationNativeBeaconFrontend (M Owner Trusted)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {I KemSK Auxiliary A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

theorem effect_frame (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    Frame (RegistrationNativeBeaconFrontend.effect (KemSK := KemSK) (mldsaSource := source) (Auxiliary := Auxiliary) query) :=
  external_frame _

theorem kem_frame (query : (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK).Domain) :
    Frame (RegistrationNativeBeaconFrontend.kem (n := n) (mldsaSource := source) (Auxiliary := Auxiliary) query) :=
  external_frame _

theorem sample_frame (work : ProbComp A) :
    Frame (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := Auxiliary) work) :=
  program_frame _ (fun query => effect_frame (.inl query)) work

theorem env_frame (change : EnvState Auxiliary → EnvState Auxiliary)
    (commutes : ∀ env, erase (change env) = erase (change (erase env))) :
    Frame (RegistrationNativeBeaconFrontend.updateEnv (n := n) (KemSK := KemSK) (mldsaSource := source) change) :=
  environment_frame change commutes

theorem hash_frame (request : registration.HashRequest) :
    Frame (RegistrationNativeBeaconFrontend.hash (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := Auxiliary) request) :=
  effect_frame _

/-- Every original constructor preflight and sampler ignores the fine journal. -/
theorem prepare_frame (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Frame (RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.prepare
  cases selected : registration.begin_server_pin ⟨edPin, keyId⟩ mlPin with
  | fail error | div => exact pure_frame _
  | ok pin =>
    apply bind_frame _ _ (sample_frame _)
    intro identity
    exact bind_frame _ _ (sample_frame _) (fun prekey => pure_frame _)

theorem append_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (keyId : U64) (pin : session.ServerAuthenticationPin)
    (identity : PqxdhJointIdentity.IdentitySeed) (prekey : PqxdhJointGapDh.ScalarBytes) :
    Frame (RegistrationNativeBeaconFrontend.appendBorn (n := n) (Auxiliary := Auxiliary) setup source edPin keyId pin identity prekey) := by
  unfold RegistrationNativeBeaconFrontend.appendBorn
  apply bind_frame _ _ (kem_frame _)
  intro born
  apply bind_frame _ _ (effect_frame _)
  intro worldOwner
  apply bind_frame _ _ get_frame
  intro owners
  apply bind_frame _ _ ?_ (fun _ => pure_frame _)
  intro before env
  simp only [StateT.run_set, StateT.run_pure, map_pure, observe, erase_idem]

/-- The complete actual constructor preserves both projected poststates with no source or success premise. -/
theorem create_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Frame (RegistrationNativeBeaconFrontend.create (n := n) (Auxiliary := Auxiliary) setup source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.create
  apply bind_frame _ _ (prepare_frame edPin mlPin keyId)
  intro prepared
  cases prepared with
  | fail error | div => exact pure_frame _
  | ok prepared => cases prepared with
    | none => exact pure_frame _
    | some prepared => exact append_frame setup edPin keyId prepared.pin prepared.identity prepared.prekey

/-- Ed signing histories and hash callbacks use exactly their current source values, independently of the fine record journal. -/
theorem outgoing_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    Frame (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup source index owner query) := by
  classical
  cases query with
  | inl query => cases query with
    | hash request => exact hash_frame request
    | sign request payload digest => exact pure_frame _
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · exact bind_frame _ _ (modify_frame _) (fun _ => pure_frame _)
    · exact pure_frame _

/-- Actual source record callbacks may append their marker, but neither side's observed reply or projected poststate depends on the previous journal. -/
theorem record_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    Frame (RegistrationNativeBeaconFrontend.record (n := n) (mldsaSource := source) (Auxiliary := Auxiliary) setup wire query) := by
  intro owners env
  exact (RegistrationBeaconReferenceNativeRecord.query (n := n) setup wire query owners env).trans
    (RegistrationBeaconReferenceNativeRecord.query (n := n) setup wire query owners (erase env)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.effect_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.effect_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.kem_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.kem_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.sample_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.sample_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.env_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.env_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.hash_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.hash_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.prepare_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.prepare_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.append_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.append_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.create_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.create_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.outgoing_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.outgoing_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.record_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameBeacon.record_frame
