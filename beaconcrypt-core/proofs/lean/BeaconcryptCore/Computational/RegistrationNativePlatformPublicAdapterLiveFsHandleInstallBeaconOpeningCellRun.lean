-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningSuffix
/-! The actual cell-opening controller exposes one opaque derivation and the original transcript continuation. The exact old and next receive chains remain separate, and administrative StateT lifts leave every state coordinate unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Value : Type} {base : OracleSpec I}

theorem beacon_reference_run (reference : RegistrationNativeSecretWord.Key)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconBaseH (liftObservedH (referenceHandleH reference))).run owners).run environment).run before) =
      pure (((before.2.1.1.roots reference, owners), environment), before) := rfl

theorem beacon_cell_lift_run (work : OracleComp CellSpec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconBaseH (liftObservedH (StateT.lift work))).run owners).run environment).run before) =
      (fun value => (((value, owners), environment), before)) <$> work := by
  simp only [beacon_base_run, lift_observed_run, StateT.run_lift, bind_pure_comp, Functor.map_map]

theorem opening_cell_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (agreement : agreement.BeaconAgreement) (dummySend dummyReceive dummyNext : ratchet.RatchetChain)
    (dummyMaterial : ratchet.RatchetMaterial) (context : record.OpenFrameContext)
    (dummyTranscript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((openingCellH setup wire ready
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
        (PqxdhServerAuthBeaconFirstOpening.opening dummySend dummyReceive dummyNext dummyMaterial context) dummyTranscript)).run
          owners).run environment).run before) =
      (match initialChainsH setup.source (before.2.1.1.roots ready.reference) with
      | none => pure (((.div, owners), environment), before)
      | some (first, second) => do
        let derived ← chainStep first
        let pending := PqxdhServerAuthBeaconFirstOpening.opening second first derived.1 derived.2 context
        match openingTranscriptH pending derived.2 with
        | .fail error => pure (((.fail error, owners), environment), before)
        | .div => pure (((.div, owners), environment), before)
        | .ok transcript =>
          ((((simulateQ (beaconRecordsH setup wire)
            (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript)).run owners).run
              environment).run before)) := by
  simp only [openingCellH, StateT.run_bind, beacon_reference_run, pure_bind]
  cases found : initialChainsH setup.source (before.2.1.1.roots ready.reference) with
  | none => simp only [StateT.run_pure]
  | some pair =>
    rcases pair with ⟨first, second⟩
    simp only [StateT.run_bind, beacon_cell_lift_run, prepareBirthH, found, bind_pure_comp, bind_map_left,
      post_birth_beacon, continueOpenH]
    apply bind_congr
    intro derived
    simp only [first_opening_payload]
    have receive : (PqxdhServerAuthBeaconFirstOpening.published (Material := ratchet.RatchetMaterial) second derived.1).receive_chain = derived.1 := rfl
    rw [receive]
    cases built : openingTranscriptH
        (PqxdhServerAuthBeaconFirstOpening.opening second first derived.1 derived.2 context) derived.2 with
    | ok transcript => rfl
    | fail error => simp only [StateT.run_pure]
    | div => simp only [StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_cell_lift_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_cell_lift_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_cell_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_cell_run
