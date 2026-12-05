-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenancePostObservation
/-! Full actual Beacon Finish composes source preparation, saved-owner agreement, post-opening and fresh persistent commit. Every outcome retains exact ordered receipt observations and the original Server token roster. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire) (publicIndex : Nat)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
variable (authenticated : registration.AuthenticatedResponse)

theorem beacon_client_fields
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH cfg index exposed wire publicIndex owner oneTime authenticated).run owners).run environment).run before)) :
    ReceiptProgress index before result.2 ∧ result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  have reached := beacon_body_fields cfg index exposed owner oneTime
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) owners environment before actual first
  have frame := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_post_frame cfg.setup wire publicIndex owner
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion actual.1.1.1)
    actual.1.1.2 actual.1.2 actual.2 result rest
  have observed := beacon_post_stable cfg.setup wire publicIndex owner
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion actual.1.1.1)
    actual.1.1.2 actual.1.2 actual.2 result rest
  exact ⟨receiptProgress_trans index before actual.2 result.2 reached.1
    (receiptProgress_frame index actual.2 result.2 frame observed), frame.sessions.trans reached.2⟩

theorem beacon_finish_fields (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconFinishBodyH cfg index exposed wire publicIndex packet).run owners).run environment).run before)) :
    ReceiptProgress index before result.2 ∧ result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconFinishBodyH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  have frame := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_frame
    (cfg := cfg) (owners := owners) (environment := environment) (before := before) publicIndex packet actual first
  have observed := prepare_finish_stable cfg.setup publicIndex packet owners environment before actual first
  have progress := receiptProgress_frame index before actual.2 frame observed
  rcases actual with ⟨⟨⟨prepared, returnedOwners⟩, returnedEnvironment⟩, current⟩
  cases prepared with
  | finished reply =>
      simp only [StateT.run_pure, mem_support_pure_iff] at rest
      exact rest.symm ▸ ⟨progress, frame.sessions⟩
  | authenticated owner oneTime authenticated =>
      have reached := beacon_client_fields cfg index exposed wire publicIndex owner oneTime authenticated
        returnedOwners returnedEnvironment current result rest
      exact ⟨receiptProgress_trans index before current result.2 progress reached.1, reached.2.trans frame.sessions⟩

theorem finish_observed_fields (packet : Option registration.ResponsePacket)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((finishObservedH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet).run before)) :
    ReceiptProgress index before result.2 ∧ result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  rw [finishObservedH, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_actual cfg index exposed wire publicIndex packet,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  have reached := beacon_finish_fields cfg index exposed wire publicIndex packet
    (maskNativeH before.2.1.1).beacons (envPartH (maskNativeH before.2.1.1).server.world)
    (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) actual first
  have progress : ReceiptProgress index before actual.2 := ⟨reached.1.chronology, reached.1.appended⟩
  have frame := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_frame actual.1.1.2 actual.1.2 actual.2.2
  exact ⟨receiptProgress_trans index before actual.2 _ progress
    (receiptProgress_frame index actual.2 _ frame rfl), frame.sessions.trans reached.2⟩

/-- Public raw Finish retains its exact parser result and complete reached controller state. -/
theorem low_finish_fields (parsed : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.finish publicIndex raw)))).run before)) :
    ReceiptProgress index ([], before) (result.1.2, result.2) ∧
      result.2.1.1.server.sessions = before.1.1.server.sessions := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_run] at supported
  simp only [runObservedH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact finish_observed_fields cfg index _
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    publicIndex _ ([], before) actual first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_client_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_client_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_finish_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_finish_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.finish_observed_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.finish_observed_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_finish_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_finish_fields
