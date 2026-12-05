-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconPrefixDrive
/-! Actual Finish preparation and the saved-owner agreement retain the same reached owner, journal, observations and persistent state. Product-state reassociation is exact for every interpreter and does not supply a source-success inverse. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- Reassociation recovers the complete original nested driver run from its flattened run, for any actual cell and coin interpreter. -/
theorem beacon_driver_nested_run (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : BState) (impl : QueryImpl CellSpec ProbComp) :
    simulateQ impl ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
      work).run before.1.1).run before.1.2).run before.2) =
      (fun result => (((result.1, result.2.1.1), result.2.1.2), result.2.2)) <$>
        simulateQ impl ((simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime) work).run before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_program_run]
  simp only [simulateQ_map, Functor.map_map, Prod.mk.eta, id_map']

/-- The original complete Finish handler delegates every saved-owner agreement query to the identical actual driver, with no source projection. -/
theorem beacon_finish_driver (cfg : Runtime n source P KemSK E base) (rootIndex ownerIndex : Nat)
    (exposed : Bool) (wire : RegistrationNativeWire.Wire) (packet : Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) :
    simulateQ (finishHandlerH (n := n) (P := P) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex ownerIndex packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift work)) =
      simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime rootIndex) work := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift, simulateQ_spec_query]
  exact simulateQ_spec_query _ _

/-- The whole original Finish client runs its actual preparation once, then the saved-owner body from the same reached state; every terminal preparation branch remains present. -/
theorem finish_client_body_run (cfg : Runtime n source P KemSK E base) (rootIndex ownerIndex : Nat)
    (exposed : Bool) (wire : RegistrationNativeWire.Wire) (packet : Option registration.ResponsePacket) :
    simulateQ (finishHandlerH (n := n) (P := P) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex ownerIndex packet)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client =
    (do
      let prepared ← prepareFinishH cfg.setup ownerIndex packet
      match prepared with
      | .finished result => pure result
      | .authenticated owner oneTime authenticated =>
          RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH cfg rootIndex exposed wire ownerIndex owner oneTime authenticated) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, simulateQ_bind,
    simulateQ_spec_query, finishHandlerH]
  apply bind_congr
  intro prepared
  cases prepared with
  | finished result => rfl
  | authenticated owner oneTime authenticated =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client,
      simulateQ_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
      RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH]
    rw [beacon_finish_driver]
    apply bind_congr
    intro result
    simp only [simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift]
    exact simulateQ_spec_query _ _

end Generic

section Control
variable {n : Nat}
local notation "source" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source Unit Unit)
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source Unit Unit)

/-- The real response preparation and literal saved-owner Entry share one complete reached state; original hashes and private rows are retained and all agreement stage laws are supplied internally. -/
theorem control_prepare_entry_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (rootIndex ownerIndex : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (before : BState)
    (found : before.1.1[ownerIndex]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (coherent : pending.control.expected_server_binding = pending.binding.server_pin.binding)
    (identity : packet.public.identity_key = pending.control.expected_server_binding.identity_public_key)
    (challenge : packet.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray (controlRuntime initial prepared).challenge)
    (handle : owner.kemHandle = (controlRuntime initial prepared).selected)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (row : before.2.2.1.2.1.1.keys[(controlRuntime initial prepared).selected]? = some pair) :
    let cfg := controlRuntime initial prepared
    ∃ (digest : CtxRomAuth.CtxDigest) (preparedResult : PreparedResult)
      (state : agreement.AgreementState) (result : EntryResult),
      preparedResult ∈ support (simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((((prepareFinishH cfg.setup ownerIndex (some packet)).run before.1.1).run before.1.2).run before.2)) ∧
      preparedResult.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) ∧
      agreement.AgreementState.new (.Beacon pending.control (RegistrationResponseExecutor.completedBinding pending digest) packet.public packet.application) = .ok state ∧
      state.input = .Beacon pending.control (RegistrationResponseExecutor.completedBinding pending digest) packet.public packet.application ∧
      result ∈ support (simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime rootIndex)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
            (RegistrationResponseExecutor.acceptedResponse pending packet digest))).run preparedResult.1.1.2).run preparedResult.1.2).run preparedResult.2)) ∧
      BeaconCandidateResult (beaconTailState owner oneTime packet.public .First
        {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := packet.public.identity_key})
        pending.control (RegistrationResponseExecutor.completedBinding pending digest) packet.public packet.application Word.atom result.1.1.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let impl := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  obtain ⟨digest, actual, preparedSupport, authenticated, rows⟩ := control_prepare_finish_rows_supported cfg.setup
    ownerIndex owner oneTime pending packet before.1.1 before.1.2 before.2 found phase impl
  have nextRow : actual.2.2.1.2.1.1.keys[cfg.selected]? = some pair := by
    change (keyRowsH actual.2.2)[cfg.selected]? = some pair
    rw [rows]
    exact row
  have nextCoherent : (RegistrationResponseExecutor.acceptedResponse pending packet digest).control.expected_server_binding =
      (RegistrationResponseExecutor.acceptedResponse pending packet digest).binding.server_pin.binding := by
    simpa only [RegistrationResponseExecutor.acceptedResponse, RegistrationResponseExecutor.completedBinding_pin] using coherent
  obtain ⟨state, result, created, input, entrySupport, metadata⟩ := control_beacon_entry_metadata_supported initial prepared
    rootIndex exposed owner oneTime world stop (RegistrationResponseExecutor.acceptedResponse pending packet digest)
    ((actual.1.1.2, actual.1.2), actual.2) nextCoherent identity challenge handle pair nextRow
  refine ⟨digest, actual, state, (((result.1, result.2.1.1), result.2.1.2), result.2.2),
    preparedSupport, authenticated, created, input, ?_, metadata⟩
  rw [beacon_driver_nested_run cfg rootIndex exposed owner oneTime _ ((actual.1.1.2, actual.1.2), actual.2) impl, support_map]
  exact ⟨result, entrySupport, rfl⟩

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_nested_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_nested_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_finish_driver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_finish_driver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_client_body_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_client_body_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_entry_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_entry_supported
