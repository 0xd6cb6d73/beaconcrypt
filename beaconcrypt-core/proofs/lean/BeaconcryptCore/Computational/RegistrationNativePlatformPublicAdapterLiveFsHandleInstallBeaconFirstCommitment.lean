-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningSuffix
/-! A first-opening transcript uses only the reached material and original public context. Mapping its opaque old and next chains separately gives exactly the original native commitment program on every transcript outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

def firstCommitmentProgram (agreement : agreement.BeaconAgreement) (send old next : ratchet.RatchetChain)
    (material : ratchet.RatchetMaterial) (context : record.OpenFrameContext) :
    OracleComp RegistrationRecordPrimitives.Spec (RustM RegistrationBeaconRecordExecutor.Result) :=
  match commitment.build_commitment_transcript material.key.bytes material.nonce.bytes context.associated_data context.tag
      1#u64 context.sender_kid with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok transcript => RegistrationBeaconRecordExecutor.program (.CommitmentRequested
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send old next material context) transcript))

theorem first_commitment_map {Send Receive : Type} (send : Send → ratchet.RatchetChain)
    (receive : Receive → ratchet.RatchetChain) (agreement : agreement.BeaconAgreement)
    (sending : Send) (old next : Receive) (material : ratchet.RatchetMaterial) (context : record.OpenFrameContext)
    (transcript : commitment.CommitmentTranscript) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native send receive agreement
      (PqxdhServerAuthBeaconFirstOpening.opening sending old next material context) transcript =
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
      (PqxdhServerAuthBeaconFirstOpening.opening (send sending) (receive old) (receive next) material context) transcript := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native, first_opening_map, id_eq]

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)
attribute [local irreducible] firstCommitmentProgram commitment.build_commitment_transcript

theorem first_commitment_suffix_source
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send old next : ChainH) (material : ratchet.RatchetMaterial) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map (renderOpenLocal cfg.setup.source root) (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((continueOpenH
        (openingTranscriptH (PqxdhServerAuthBeaconFirstOpening.opening send old next material context) material)
        (fun transcript => simulateQ (beaconRecordsH cfg.setup wire)
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready
            (PqxdhServerAuthBeaconFirstOpening.opening send old next material context) transcript))).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((simulateQ (sourceBeaconRecords cfg wire)
          (firstCommitmentProgram (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready)
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle send))
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle old))
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle next))
            material context)).run owners).run environment)).run (projectObserved cfg.setup.source root before) := by
  obtain ⟨transcript, built⟩ := BeaconcryptCore.PanicFreedom.build_commitment_transcript_ok
    material.key.bytes material.nonce.bytes context.associated_data context.tag 1#u64 context.sender_kid
  have sourceProgram : firstCommitmentProgram
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready)
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle send))
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle old))
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle next))
      material context = RegistrationBeaconRecordExecutor.program (.CommitmentRequested
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready)
          (PqxdhServerAuthBeaconFirstOpening.opening
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle send))
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle old))
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source root) (chainHandle next))
            material context) transcript)) := by
    unfold firstCommitmentProgram
    rw [built]
  rw [first_opening_transcript, built, sourceProgram]
  simp only [continueOpenH]
  have compared := beacon_commitment_suffix_source cfg index root exposed wire roots ready
    (PqxdhServerAuthBeaconFirstOpening.opening send old next material context) transcript owners environment before
  rw [first_commitment_map] at compared
  exact compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.firstCommitmentProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.firstCommitmentProgram
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_commitment_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_commitment_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_commitment_suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_commitment_suffix_source
